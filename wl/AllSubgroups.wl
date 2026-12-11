(* ::Package:: *)

(* AI assisted AllSubgroups.wl *)


cClosure = Compile[
  {{mt, _Integer, 2}, {inv, _Integer, 1}, {id, _Integer, 0}, {seeds, _Integer, 1}},
  Module[{n = Length[mt], inSet, queue, cnt = 1, pos = 1, a, i, p, g0, ns = Length[seeds], gens},
    inSet = Table[0, {n}];
    queue = Table[0, {n}];
    inSet[[id]] = 1; queue[[1]] = id;
    gens = Table[0, {2 ns}];
    Do[gens[[2 i - 1]] = seeds[[i]]; gens[[2 i]] = inv[[seeds[[i]]]], {i, ns}];
    While[pos <= cnt,
      a = queue[[pos++]];
      Do[
        g0 = gens[[i]]; p = mt[[a, g0]];
        If[inSet[[p]] == 0, inSet[[p]] = 1; queue[[++cnt]] = p],
        {i, 2 ns}]];
    inSet
  ], RuntimeOptions -> "Speed"];

cNormalizer = Compile[
  {{mt, _Integer, 2}, {inv, _Integer, 1}, {hSet, _Integer, 1}, {hgens, _Integer, 1}},
  Module[{n = Length[mt], ng = Length[hgens], out, cnt = 0, x, k, ok, p},
    out = Table[0, {n}];
    Do[
      ok = 1;
      Do[p = mt[[mt[[x, hgens[[k]]]], inv[[x]]]];
        If[hSet[[p]] == 0, ok = 0; Break[]], {k, ng}];
      If[ok == 1, out[[++cnt]] = x],
      {x, n}];
    Take[out, cnt]
  ], RuntimeOptions -> "Speed"];

cCosetReps = Compile[
  {{mt, _Integer, 2}, {hSet, _Integer, 1}, {hels, _Integer, 1}},
  Module[{n = Length[mt], nh = Length[hels], visited = hSet, reps, cnt = 0, g, j},
    reps = Table[0, {n}];
    Do[
      If[visited[[g]] == 0,
        reps[[++cnt]] = g;
        Do[visited[[mt[[hels[[j]], g]]]] = 1, {j, nh}]],
      {g, n}];
    Take[reps, cnt]
  ], RuntimeOptions -> "Speed"];

cSubsetQ = Compile[{{a, _Integer, 1}, {b, _Integer, 1}},
  Module[{i, ok = 1},
    Do[If[a[[i]] > b[[i]], ok = 0; Break[]], {i, Length[a]}]; ok
  ], RuntimeOptions -> "Speed"];

normalizeGroup[g_] := Which[
  ListQ[g] && g === {}, PermutationGroup[{Cycles[{}]}],
  ListQ[g] && AllTrue[g, Head[#] === Cycles &], PermutationGroup[g],
  True, g];

minimizeGens[mt_, inv_, id_, gensIn_, target_] := Module[{g = gensIn, i = 1, t},
  While[i <= Length[g],
    t = Delete[g, i];
    If[cClosure[mt, inv, id, t] === target, g = t, i++]];
  g];

solvableQ[mt_, inv_, id_, gens_] := Module[
  {cur = gens, curSet, curOrd, comms, L, seen, changed, p, nxtSet, nxtOrd, r = 0},
  curSet = cClosure[mt, inv, id, cur]; curOrd = Total[curSet];
  While[r++ < 64,
    If[curOrd === 1, Return[True]];
    cur = minimizeGens[mt, inv, id, cur, curSet];
    comms = Flatten@Table[mt[[mt[[mt[[inv[[a]], inv[[b]]]], a]], b]], {a, cur}, {b, cur}];
    L = Union[comms]; seen = AssociationThread[L -> True]; changed = True;
    While[changed,
      changed = False;
      Do[Do[
        p = mt[[mt[[g, l]], inv[[g]]]];
        If[!KeyExistsQ[seen, p], AppendTo[L, p]; seen[p] = True; changed = True],
        {g, cur}], {l, L}]];
    nxtSet = cClosure[mt, inv, id, L]; nxtOrd = Total[nxtSet];
    If[nxtOrd === 1, Return[True]];
    If[nxtSet === curSet || cSubsetQ[nxtSet, curSet] == 0 || Length[L] > 2000, Return[False]];
    cur = If[Length[L] > 256, L, minimizeGens[mt, inv, id, L, nxtSet]];
    curSet = nxtSet; curOrd = nxtOrd];
  False];

enumerateSubgroups[gIn_] := Module[
  {g = normalizeGroup[gIn], elems, n, id, mt, inv, gens, solv,
   triv, subs, known, posn = 1, hset, hg, hord, nidx, covered,
   hels, reps, newRecs, kset, kord, gset, ord},
  elems = GroupElements[g];
  n = Length[elems];
  id = GroupElementPosition[g, Cycles[{}]];
  mt = GroupMultiplicationTable[g];
  inv = Table[FirstPosition[mt[[i]], id][[1]], {i, n}];
  gens = DeleteCases[GroupGenerators[g], Cycles[{}]];
  gens = If[gens === {}, {}, GroupElementPosition[g, gens]];
  solv = solvableQ[mt, inv, id, gens];
  triv = ReplacePart[ConstantArray[0, n], id -> 1];
  subs = {{triv, {}, 1}};
  known = <|triv -> 1|>;
  While[posn <= Length[subs],
    {hset, hg, hord} = subs[[posn++]];
    newRecs = {};
    If[solv,
      nidx = cNormalizer[mt, inv, hset, hg];
      covered = hset;
      Do[
        If[covered[[x]] == 1, Continue[]];
        kset = cClosure[mt, inv, id, Append[hg, x]];
        kord = Total[kset];
        If[kord > hord && Divisible[kord, hord] && PrimeQ[kord/hord],
          covered = BitOr[covered, kset];
          If[!KeyExistsQ[known, kset],
            gset = minimizeGens[mt, inv, id, Append[hg, x], kset];
            AppendTo[newRecs, {kset, gset, kord}];
            known[kset] = 1]],
        {x, nidx}],
      hels = Flatten[Position[hset, 1, 1]];
      reps = cCosetReps[mt, hset, hels];
      Do[
        kset = cClosure[mt, inv, id, Append[hg, x]];
        If[!KeyExistsQ[known, kset],
          gset = minimizeGens[mt, inv, id, Append[hg, x], kset];
          AppendTo[newRecs, {kset, gset, Total[kset]}];
          known[kset] = 1],
        {x, reps}]];
    If[newRecs =!= {}, subs = Join[subs, newRecs]]];
  ord = SortBy[Range[Length[subs]], {subs[[#, 3]] &, # &}];
  subs = subs[[ord]];
  {subs[[All, 1]], subs[[All, 3]],
   Table[PermutationGroup[If[s[[2]] === {}, {Cycles[{}]}, elems[[s[[2]]]]]], {s, subs}]}];

AllSubgroups[g_] := Last[enumerateSubgroups[g]]

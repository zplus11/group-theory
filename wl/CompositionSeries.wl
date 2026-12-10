(* ::Package:: *)

Get[FileNameJoin[{DirectoryName[$InputFileName], "Helpers.wl"}]];
Get[FileNameJoin[{DirectoryName[$InputFileName], "DerivedSubgroup.wl"}]];
Get[FileNameJoin[{DirectoryName[$InputFileName], "NormalClosure.wl"}]];


CompositionSeries // ClearAll;
$exactLimit = 2 10^5;


CompositionSeries::Unverified =
	"A primitive perfect factor of order `1` was assumed simple.";


CompositionSeries::BadLift =
	"Could not lift a subgroup through the quotient map.";


CompositionSeries[group_?groupQ /; MemberQ[$sporadicHeads, Head[group]]] := {group, triv}


CompositionSeries[group_?groupQ] :=
	Module[
		{der, orbs, blocks, subgroup, ker, gens, hs, hhs},
		
		Which[
			GroupOrder[group] == 1, {group},
			(der = DerivedSubgroup[group]; GroupOrder[der] < GroupOrder[group]),
				Join[Most[refine[group, der]], CompositionSeries[der]],
			True,
				orbs = movedOrbits[group];
				blocks = If[Length[orbs] > 1,
					List /@ First[orbs],
					blockSystem[group, First[orbs]]];
				If[blocks === None,
					leaf[group],
					{subgroup, ker, gens, hs} = imageAction[group, blocks];
					hhs = CompositionSeries[subgroup];
					Join[{group}, liftGroup[#, subgroup, ker, gens, hs] & /@
						Rest[Most[hhs]], CompositionSeries[ker]]]]]


movedOrbits[group_] := Select[GroupOrbits[group], Length[#] > 1 &]


orderModulo[g_, k_] :=
	Module[
		{m = LCM @@ (Length /@ First[g])},
		
		Do[
			While[Mod[m, p] == 0 \[And]
				GroupElementQ[k, PermutationPower[g, m/p]],
				m = m/p],
			{p, Select[FactorInteger[m][[All, 1]], # > 1 &]}];
		m]


refine[group_, der_] :=
	Module[
		{k = der, up = {der}, m, x, q, primes},
		
		Do[
			If[\[Not] GroupElementQ[k, g],
				m = orderModulo[g, k];
				primes = Flatten[ConstantArray @@@ FactorInteger[m]];
				q = m;
				Do[q = q/p;
					k = PermutationGroup[Append[GroupGenerators[k], PermutationPower[g, q]]];
					AppendTo[up, k],
					{p, primes}]],
			{g, GroupGenerators[group]}];
		
		Reverse[up]]


minBlock[gens_, pts_, a_, b_] :=
	Module[
		{parent = AssociationThread[pts, pts], find, queue = {{a, b}}, x, y, rx, ry},
		
		find[u_] := If[parent[u] === u, u, find[parent[u]]];
		While[queue =!= {},
			{x, y} = First[queue];
			queue = Rest[queue];
			rx = find[x]; ry = find[y];
			If[rx =!= ry,
				parent[rx] = ry;
				Do[AppendTo[queue, {PermutationReplace[rx, g], PermutationReplace[ry, g]}],
					{g, gens}]]];
		GatherBy[pts, find]]


blockSystem[group_, pts_] := 
	Module[
		{gens = GroupGenerators[group], a = First[pts], reps, bl},
		
		reps = First /@ GroupOrbits[GroupStabilizer[group, {a}], Rest[pts]];
		Catch[
			Do[bl = minBlock[gens, pts, a, b];
				If[Length[bl] > 1, Throw[bl]],
				{b, reps}];
			None]]


imageAction[group_, blocks_] :=
	Module[
		{gens = GroupGenerators[group], n, k = Length[blocks], blockOf, hs, comb, ker},
		
		blockOf = Association @ Flatten[MapIndexed[Function[{blk, i},
						(# -> First[i]) & /@ blk], blocks]];
		hs = Table[PermutationCycles[Table[blockOf[PermutationReplace[
							First[blocks[[j]]], group]], {j, k}]],
				{group, gens}];
		ker = If[Length[First[blocks]] == 1,
			GroupStabilizer[group, First /@ blocks],
			n = Max[PermutationMax /@ gens];
			comb = MapThread[PermutationProduct[#1, Cycles[First[#2] + n]] &,
				{gens, hs}];
			GroupStabilizer[PermutationGroup[comb], n + Range[k]]];
		{PermutationGroup[hs], mk[GroupGenerators[ker]], gens, hs}]


liftGroup[mm_, subgroup_, ker_, gens_, hs_] :=
	Module[
		{hg = GroupGenerators[subgroup], tbl, back, pre},
		
		tbl = Association @ Thread[hs -> gens]; (* image -> a preimage *)
		back[i_Integer] :=
			With[
				{g = Lookup[tbl, hg[[Abs[i]]], $Failed]},
				
				Which[g === $Failed, $Failed,
					i > 0, g,
					True, InversePermutation[g]]];
		pre = Table[PermutationProduct @@ Prepend[back /@ GroupElementToWord[subgroup, m], id],
			{m, GroupGenerators[mm]}];
		If[FreeQ[pre, $Failed | _Missing],
			mk[Join[GroupGenerators[ker], pre]],
			Message[CompositionSeries::BadLift]; $Failed]]


classReps[group_] :=
	Module[
		{gens = GroupGenerators[group], n, gl, gi, seen = <||>, reps = {}, front, xl},
		
		n = Max[1, Max[PermutationMax /@ gens]];
		gl = PermutationList[#, n] & /@ gens;
		gi = InversePermutation /@ gl;
		Do[xl = PermutationList[x, n];
			If[\[Not] KeyExistsQ[seen, xl], AppendTo[reps, x];
			seen[xl] = True;
			front = {xl};
			While[front =!= {},
				front = Flatten[Reap[Do[Do[With[{c = gi[[j]][[y[[gl[[j]]]]]]},
							If[\[Not] KeyExistsQ[seen, c], seen[c] = True; Sow[c]]],
						{j, Length[gl]}],
					{y, front}]][[2]], 1]]],
			{x, GroupElements[group]}];
		reps]


maximalNormal[group_] :=
	Module[
		{h = triv, k, ord = GroupOrder[group]},
		
		Do[If[\[Not] GroupElementQ[h, x],
			k = NormalClosure[group, Append[GroupGenerators[h], x]];
			If[GroupOrder[k] < ord,
				h = k]],
			{x, DeleteCases[classReps[group], id]}];
		h]


leaf[group_] :=
	Module[
		{n = Length[First[movedOrbits[group]]], ord = GroupOrder[group], nrm},
		
		Which[
			n >= 5 && ord == n!/2, {group, triv},
			ord > $exactLimit, (* A_n *)
				(Message[CompositionSeries::Unverified, ord]; {group, triv}),
			True,
				nrm = maximalNormal[group];
				If[GroupOrder[nrm] == 1,
					{group, nrm},
					Prepend[CompositionSeries[nrm], group]]]]

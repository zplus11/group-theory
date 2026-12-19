(* ::Package:: *)

$groupHeads = {
	PermutationGroup, CyclicGroup, DihedralGroup, SymmetricGroup,
	AlternatingGroup, AbelianGroup, MathieuGroupM11, MathieuGroupM12,
	MathieuGroupM22, MathieuGroupM23, MathieuGroupM24, HigmanSimsGroupHS,
	McLaughlinGroupMcL, JankoGroupJ1, JankoGroupJ2, JankoGroupJ3,
	JankoGroupJ4, ConwayGroupCo1, ConwayGroupCo2, ConwayGroupCo3,
	SuzukiGroupSuz, HeldGroupHe, RudvalisGroupRu, FischerGroupFi22,
	FischerGroupFi23, FischerGroupFi24Prime, TitsGroupT, ONanGroupON,
	HaradaNortonGroupHN, ThompsonGroupTh, LyonsGroupLy, BabyMonsterGroupB,
	MonsterGroupM};
$groupPattern = Alternatives @@ (Blank /@ $groupHeads);
$sporadicHeads = {
	MathieuGroupM11, MathieuGroupM12, MathieuGroupM22, MathieuGroupM23,
	MathieuGroupM24, HigmanSimsGroupHS, McLaughlinGroupMcL, JankoGroupJ1, JankoGroupJ2,
	JankoGroupJ3, JankoGroupJ4, ConwayGroupCo1, ConwayGroupCo2, ConwayGroupCo3,
	SuzukiGroupSuz, HeldGroupHe, RudvalisGroupRu, FischerGroupFi22, FischerGroupFi23,
	FischerGroupFi24Prime, TitsGroupT, ONanGroupON, HaradaNortonGroupHN,
	ThompsonGroupTh, LyonsGroupLy, BabyMonsterGroupB, MonsterGroupM};
groupQ[x_] :=
	MatchQ[x, $groupPattern]


subQ[group_, subgroupgens_] :=
	TrueQ @ AllTrue[subgroupgens, GroupElementQ[group, #] &]


id =
	Cycles[{}];


triv =
	PermutationGroup[{id}];


comm[h_, g_] :=
	PermutationProduct[InversePermutation[h], InversePermutation[g], h, g]


conj[k_, g_] :=
	PermutationProduct[InversePermutation[g], k, g]


mk[gens_List] :=
	If[gens === {}, triv, PermutationGroup[gens]]


shiftPermutation[Cycles[c_], k_] :=
	Cycles[Map[# + k &, c, {2}]]


validGeneratorsQ[g1_, images_List] :=
	Module[
		{gens = GroupGenerators[g1]},
		
		And @@ MapThread[
			Divisible[PermutationOrder[#1],
				PermutationOrder[#2]] &,
					{gens,images}]]


comp[p_List, q_List] :=
	q[[p]]


orbitTrans[gens_List, b_Integer, n_Integer] :=
	Module[
		{t = <|b -> Range[n]|>, queue = {b}, i = 1, x, y},
		
		While[i <= Length[queue],
			x = queue[[i]]; i++;
			Do[
				y = s[[x]];
				If[\[Not] KeyExistsQ[t, y],
					t[y] = comp[t[x], s];
					AppendTo[queue, y]],
				{s, gens}]];
		t]


orbitsAlong[group_, base_List, n_Integer] :=
	Module[
		{h = group, t},
		
		Table[
			t = orbitTrans[PermutationList[#, n] & /@ GroupGenerators[h], b, n];
			h = GroupStabilizer[h, {b}];
			t,
			{b, base}]]


chain[group_, n_Integer, hint_ : Automatic] :=
	Module[
		{c = GroupStabilizerChain[group, GroupActionBase -> hint], bb},
		
		bb = c[[-1, 1]];
		{bb, Table[
			orbitTrans[PermutationList[#, n] & /@ GroupGenerators[c[[l, 2]]], bb[[l]], n],
			{l, Length[bb]}]}]


intersect[g1_, g2_] :=
	Module[
		{n, id, bb, go, ho, k, rec, kk = {}, oK, x},
		
		n = Max[1, Cases[{GroupGenerators[g1], GroupGenerators[g2]}, _Integer, Infinity]];
		id = Range[n];
		{bb, go} = chain[g1, n];
		ho = orbitsAlong[g2, bb, n];
		k = Length[bb];
		
		rec[lv_, pt_, j_, g_, u_] :=
			If[j > k,
				If[GroupElementQ[g2, PermutationCycles[g]], g, None],
				Module[
					{gi = Ordering[g], ui = Ordering[u]},
					
					Catch[
						Do[
							With[{s = Lookup[go[[j]], gi[[c]]], t = Lookup[ho[[j]], ui[[c]]]},
								If[\[Not] MissingQ[s] \[And] \[Not] MissingQ[t],
									With[{y = rec[lv, pt, j + 1, comp[s, g], comp[t, u]]},
										If[y =!= None, Throw[y]]]]],
							{c, If[j == lv, {pt}, Sort[g[[Keys[go[[j]]]]]]]}];
						None]]];
		
		Do[oK = Keys @ orbitTrans[kk, bb[[lev]], n];
			Do[
				If[\[Not] MemberQ[oK, gam] \[And] (x = rec[lev, gam, lev, id, id]) =!= None,
					AppendTo[kk, x];
					oK = Keys @ orbitTrans[kk, bb[[lev]], n]],
				{gam, Sort @ Intersection[Keys[go[[lev]]], Keys[ho[[lev]]]]}],
			{lev, k, 1, -1}];
		
		PermutationGroup[PermutationCycles /@ kk]]


factorUn[n_] :=
	If[n <= 2,
		{1},
		Sort @ Flatten[MapApply[
				{p, k} |-> If[p ==2,
					Which[k == 1, {}, k == 2, {2}, k >= 3, {2, 2^(k-2)}],
					{(p - 1) p^(k-1)}]],
				FactorInteger[n]]]


index[group_, subgroup_] :=
	GroupOrder[group] / GroupOrder[subgroup]


cosetData[group_, subgroup_] :=
	Module[
		{gens, subgroupgens, deg,
		 orb, key, reps, n, buckets, tab,
		 i, k, j, x, id},
		
		gens = GroupGenerators[group];
		subgroupgens = GroupGenerators[subgroup];
		
		deg = Max[1, PermutationMax /@ Join[gens, subgroupgens]];
		orb = First @ MaximalBy[GroupOrbits[subgroup, Range[deg]], Length];
		key[g_] := Sort @ PermutationReplace[orb, g];
		
		(* Hx = Hy iff x y^-1 in H *)
		id = Cycles[{}];
		reps = <|1 -> id|>;
		n = 1;
		buckets = <|key[id] -> {1}|>;
		tab = <||>;
		i = 1;
		While[i <= n,
			Do[
				x = PermutationProduct[reps[i], gens[[t]]];
				k = key[x];
				j = SelectFirst[Lookup[buckets, Key[k], {}],
					GroupElementQ[subgroup,
						PermutationProduct[x, InversePermutation[reps[#]]]] &, None];
				If[j === None,
					n++;
					reps[n] = x;
					j = n;
					buckets[k] = Append[Lookup[buckets, Key[k], {}], j]];
				tab[{i, t}] = j,
					{t, Length @ gens}];
			i++];
			Values[reps]]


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


primaryPart[gens_, groupOrder_, {p_, exponent_}] :=
	Module[
		{powers = gens, order = groupOrder, remaining = exponent,
		
		ranks = {}, next, rank},
		While[remaining > 1 && (ranks === {} || Last[ranks] > 1),
			powers = PermutationPower[#, p] & /@ powers;
			next = GroupOrder[PermutationGroup[powers]];
			rank = IntegerExponent[Quotient[order, next], p];
			AppendTo[ranks, rank];
			remaining -= rank;
			order = next];
		
		ranks = Join[ranks, ConstantArray[1, remaining]];
		p^Table[Count[ranks, r_ /; r >= j], {j, First[ranks]}]]


normalClosure[group_, gens_, seedgens_] :=
	Catch[
		Module[
			{orderG, pairs, normalgens, normalclosure, queue, next, c},
			
			orderG = GroupOrder[group];
			pairs = Transpose[{gens, InversePermutation /@ gens}];
			normalgens = seedgens;
			normalclosure = PermutationGroup[normalgens];
			If[GroupOrder[normalclosure] === orderG, Throw @ group];
			queue = seedgens;
			
			While[queue =!= {},
				next = {};
				Do[
					c = PermutationProduct[pair[[1]], x, pair[[2]]];
					If[\[Not] GroupElementQ[normalclosure, c],
						AppendTo[normalgens, c];
						normalclosure = PermutationGroup[normalgens];
						If[GroupOrder[normalclosure] === orderG, Throw @ group];
						AppendTo[next, c]],
						{x, queue}, {pair, pairs}];
				queue = next];
			
			Throw @ normalclosure]]

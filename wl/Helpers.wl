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
		ho = Last @ chain[g2, n, bb];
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

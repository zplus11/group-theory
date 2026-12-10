(* ::Package:: *)

Get[FileNameJoin[{DirectoryName[$InputFileName], "Helpers.wl"}]];
Get[FileNameJoin[{DirectoryName[$InputFileName], "GroupHomomorphism.wl"}]];


GroupCore // ClearAll;


GroupCore::InvalidSubgroup =
	"`2` is not a subgroup of `1`.";


GroupCore[group_?groupQ, subgroup_?groupQ] :=
	Module[
		{gens, subgroupgens, deg,
		 orb, key,
		 reps, buckets, tab, i, k, j, m, x,
		 imgs, core},
		
		gens  = GroupGenerators[group];
		subgroupgens = GroupGenerators[subgroup];
		
		(* sub must be a subgroup: *)
		If[\[Not] subQ[group, subgroupgens],
			Message[GroupCore::InvalidSubgroup, group, subgroup]; Return[$Failed]];
		
		(* core of {e} is {e} *)
		If[GroupOrder[subgroup] == 1,
			Return[PermutationGroup[{Cycles[{}]}]]];
		
		(* core of group is group *)
		If[GroupOrder[group] == GroupOrder[subgroup],
			Return[group]];

		deg = Max[1, PermutationMax /@ Join[gens, subgroupgens]];
		
		orb = First @ MaximalBy[GroupOrbits[subgroup, Range[deg]], Length];
		key[g_] := Sort @ PermutationReplace[orb, g];
		
		(* right-coset enumeration: Hx = Hy iff x y^-1 in H *)
		reps = {Cycles[{}]};
		buckets = <|key[Cycles[{}]] -> {1}|>;
		tab = <||>;
		i = 1;
		While[i <= Length[reps],
			Do[
				x = PermutationProduct[reps[[i]], gens[[t]]];
				k = key[x];
				j = SelectFirst[Lookup[buckets, Key[k], {}],
					GroupElementQ[subgroup,
						PermutationProduct[x, InversePermutation[reps[[#]]]]] &, None];
				If[j === None,
					AppendTo[reps, x];
					j = Length[reps];
					buckets[k] = Append[Lookup[buckets, Key[k], {}], j]];
				tab[{i, t}] = j,
				{t, Length @ gens}];
			i++];
		m = Length[reps];
		If[m == 1,
			(* sub == group, so core is group *)
			Return[group]];
		
		(* images of the generators in Sym(m): the coset action *)
		imgs = Table[PermutationCycles[Table[tab[{i, t}], {i, m}]], {t, Length @ gens}];
		
		(* the homomorphism G -> Sym(m); its kernel is the core *)
		core = GroupHomomorphism[group,
			PermutationGroup[imgs], AssociationThread[gens -> imgs]]["KernelGroup"];
		If[GroupOrder[core] == GroupOrder[subgroup],
			(* then *) subgroup, (* else *) core]]


GroupCore[group_?groupQ, subgroup : {_List | _Cycles ..}] :=
	GroupCore[group, PermutationGroup[subgroup]]

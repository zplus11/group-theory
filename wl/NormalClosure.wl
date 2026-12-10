(* ::Package:: *)

Get[FileNameJoin[{DirectoryName[$InputFileName], "Helpers.wl"}]];


NormalClosure // ClearAll;


NormalClosure::InvalidSubgroup =
	"`2` is not a subgroup of `1`.";


NormalClosure::InvalidSubset =
	"`2` is not a subset of `1`.";


NormalClosure[group_?groupQ, elems : {(_Cycles | _?PermutationListQ) ...}] :=
	Catch[
		Module[
			{gens, subsetgens},
			
			gens = Check[GroupGenerators[group], $Failed];
			subsetgens = Check[PermutationCycles /@ elems, $Failed];
			If[subsetgens === $Failed \[Or] gens === $Failed,
				Throw[$Failed]];
			
			subsetgens = DeleteCases[subsetgens, Cycles[{}]];
			If[\[Not] AllTrue[subsetgens, GroupElementQ[group, #] &],
				Message[NormalClosure::InvalidSubset, group, elems];
					Throw[$Failed]];
			
			If[subsetgens === {}, Throw @ PermutationGroup[{}]];
			
			normalClosure[group, gens, subsetgens]]]


NormalClosure[group_?groupQ, subgroup_?groupQ] :=
	Catch[
		Module[
			{gens, subgroupgens, res},
			
			gens = Check[GroupGenerators[group], $Failed];
			subgroupgens = Check[GroupGenerators[subgroup], $Failed];
			If[subgroupgens === $Failed \[Or] gens === $Failed,
				Throw[$Failed]];
			
			(* sub must be a subgroup: *)
			If[\[Not] subQ[group, subgroupgens],
				Message[NormalClosure::InvalidSubgroup, group, subgroup];
					Throw[$Failed]];
			
			If[GroupOrder[subgroup] === 1, Throw @ subgroup];
			If[GroupOrder[group] === GroupOrder[subgroup], Throw @ group];
			
			res = normalClosure[group, gens, subgroupgens];
			If[GroupOrder[res] === GroupOrder[subgroup],
				(* then *) Throw @ subgroup, (* else *) Throw @ res]]]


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

(* ::Package:: *)

Get[FileNameJoin[{DirectoryName[$InputFileName], "Helpers.wl"}]];


NormalSubgroupQ // ClearAll;


NormalSubgroupQ[group_?groupQ, subgroup_?groupQ] :=
	Module[
		{groupgens, subgroupgens},
		
		groupgens = Check[GroupGenerators[group], $Failed];
		subgroupgens = Check[GroupGenerators[subgroup], $Failed];
		
		If[groupgens === $Failed \[Or] subgroupgens === $Failed,
			Return @ $Failed];
			
		If[\[Not] AllTrue[subgroupgens,
			GroupElementQ[group, #] &], Return @ False];
		
		Return @ AllTrue[
			Tuples[{groupgens, subgroupgens}],
				GroupElementQ[subgroup,
					PermutationProduct[InversePermutation[#[[1]]], #[[2]], #[[1]]]] &]]

(* ::Package:: *)

Get[FileNameJoin[{DirectoryName[$InputFileName], "Helpers.wl"}]];
Get[FileNameJoin[{DirectoryName[$InputFileName], "NormalClosure.wl"}]];


DerivedSubgroup // ClearAll;


DerivedSubgroup[group_?groupQ] :=
	Module[
		{gens, commutators},
		
		gens = Check[GroupGenerators[group], $Failed];
		If[gens === $Failed, Return @ $Failed];
		
		commutators = PermutationProduct[
				InversePermutation[#1],
				InversePermutation[#2],
				#1, #2
			] & @@@ Subsets[gens, {2}];
		
		NormalClosure[group, commutators]]

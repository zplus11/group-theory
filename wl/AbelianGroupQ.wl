(* ::Package:: *)

Get[FileNameJoin[{DirectoryName[$InputFileName], "Helpers.wl"}]];


AbelianGroupQ // ClearAll;


AbelianGroupQ[group_?groupQ] :=
	Module[
		{gens},
		
		gens = Check[GroupGenerators[group], $Failed];
		If[gens === $Failed,
			$Failed,
			TrueQ @ AllTrue[Subsets[gens, {2}],
				PermutationProduct @@ # == PermutationProduct @@ Reverse[#] &]]]

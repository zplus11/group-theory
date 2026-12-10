(* ::Package:: *)

Get[FileNameJoin[{DirectoryName[$InputFileName], "Helpers.wl"}]];
Get[FileNameJoin[{DirectoryName[$InputFileName], "AbelianGroupQ.wl"}]];


GroupCyclicQ // ClearAll;


GroupCyclicQ[group_?groupQ] :=
	Module[
		{gens},
		
		gens = Check[GroupGenerators[group], $Failed];
		(* no data == no respose *)
		If[gens === $Failed, Return @ $Failed];
		(* A group of order <= 3 is always cyclic: *)
		If[GroupOrder[group] <= 3,
			Return @ True];
		(* a cyclic group is always Abelian, thus: *)
		If[\[Not] AbelianGroupQ[group],
			Return @ False];
		(* an Abelian group is cyclic iff its order equals the LCM
			of orders of generators: *)
		If[GroupOrder[group] !=
			LCM @@ PermutationOrder /@ gens,
			Return @ False];
		Return @ True]

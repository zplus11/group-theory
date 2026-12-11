(* ::Package:: *)

Get[FileNameJoin[{DirectoryName[$InputFileName], "Helpers.wl"}]];
Get[FileNameJoin[{DirectoryName[$InputFileName], "AbelianGroupQ.wl"}]];


AbelianGroupInvariants // ClearAll;


AbelianGroupInvariants::NotAbelian =
	"`1` is not an Abelian group.";


AbelianGroupInvariants[group_?groupQ] :=
	Module[
		{gens, order},
		
		gens = Check[GroupGenerators[group], $Failed];
		If[gens === $Failed,
			Return @ $Failed];
		If[\[Not] AbelianGroupQ[group],
			Message[AbelianGroupInvariants::NotAbelian, group]; Return @ $Failed];
		order = GroupOrder[group];
		Sort[Flatten[
			primaryPart[gens, order, #] & /@
				DeleteCases[FactorInteger[order], {1, 1}]]]]

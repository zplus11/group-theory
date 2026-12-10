(* ::Package:: *)

Get[FileNameJoin[{DirectoryName[$InputFileName], "Helpers.wl"}]];
Get[FileNameJoin[{DirectoryName[$InputFileName], "AbelianGroupQ.wl"}]];


GroupAbelianInvariants // ClearAll;


GroupAbelianInvariants::NotAbelian =
	"`1` is not an Abelian group.";


GroupAbelianInvariants[group_?groupQ] :=
	Module[
		{gens, order},
		
		gens = Check[GroupGenerators[group], $Failed];
		If[gens === $Failed,
			Return @ $Failed];
		If[\[Not] AbelianGroupQ[group],
			Message[GroupAbelianInvariants::NotAbelian, group]; Return @ $Failed];
		order = GroupOrder[group];
		Sort[Flatten[
			primaryPart[gens, order, #] & /@
				DeleteCases[FactorInteger[order], {1, 1}]]]]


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

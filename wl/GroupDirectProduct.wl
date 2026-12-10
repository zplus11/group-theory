(* ::Package:: *)

Get[FileNameJoin[{DirectoryName[$InputFileName], "Helpers.wl"}]];


GroupDirectProduct // ClearAll;


GroupDirectProduct[g1_?groupQ] :=
	g1


GroupDirectProduct[g1_?groupQ, g2_?groupQ] :=
	Module[
		{k, gens1, gens2},
		
		k = PermutationMax[g1];
		gens1 = GroupGenerators[g1];
		gens2 = shiftPermutation[#, k] & /@ GroupGenerators[g2];
		If[ \[Not] MatchQ[gens1, {Cycles[_] .. }] \[Or]
			\[Not] MatchQ[gens2, {Cycles[_] ..}],
				Return[$Failed]];
		PermutationGroup @ Join[gens1,gens2]]


GroupDirectProduct[g1_?groupQ, g2_?groupQ, gs__?groupQ] :=
	Fold[GroupDirectProduct, GroupDirectProduct[g1, g2], {gs}]

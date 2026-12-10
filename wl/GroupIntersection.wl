(* ::Package:: *)

Get[FileNameJoin[{DirectoryName[$InputFileName], "Helpers.wl"}]];


GroupIntersection // ClearAll;


GroupIntersection[group1_?groupQ, group2_?groupQ, groups__?groupQ] :=
	Fold[
		GroupIntersection,
		GroupIntersection[group1, group2],
		{groups}]


GroupIntersection[group1_?groupQ, group2_?groupQ] :=
	Which[
		AllTrue[GroupGenerators[group1], GroupElementQ[group2, #] &],
			group1,
		AllTrue[GroupGenerators[group2], GroupElementQ[group1, #] &],
			group2,
		GCD[GroupOrder[group1], GroupOrder[group2]] == 1,
			PermutationGroup[{Cycles[{}]}],
		True,
			intersect[group1, group2]]

(* ::Package:: *)

Get[FileNameJoin[{DirectoryName[$InputFileName], "Helpers.wl"}]];


SubgroupQ // ClearAll;


SubgroupQ[group_?groupQ, subgroup_?groupQ] :=
	If[\[Not] Divisible[GroupOrder[group], GroupOrder[subgroup]],
		False,
		TrueQ @ AllTrue[GroupGenerators[subgroup],
		GroupElementQ[group, #] &]]

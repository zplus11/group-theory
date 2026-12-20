(* ::Package:: *)

Get[FileNameJoin[{DirectoryName[$InputFileName], "Helpers.wl"}]];


PGroupQ // ClearAll;


PGroupQ[group_?groupQ] :=
	With[{ord = GroupOrder[group]}, ord == 1 \[Or] PrimePowerQ[ord]]

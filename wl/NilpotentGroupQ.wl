(* ::Package:: *)

Get[FileNameJoin[{DirectoryName[$InputFileName], "Helpers.wl"}]];
Get[FileNameJoin[{DirectoryName[$InputFileName], "LowerCentralSeries.wl"}]];


NilpotentGroupQ // ClearAll;


NilpotentGroupQ[group_?groupQ] :=
	GroupOrder @ Last @ LowerCentralSeries[group] === 1

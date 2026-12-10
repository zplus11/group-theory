(* ::Package:: *)

Get[FileNameJoin[{DirectoryName[$InputFileName], "Helpers.wl"}]];
Get[FileNameJoin[{DirectoryName[$InputFileName], "GroupIntersection.wl"}]];


GroupCenter // ClearAll;


GroupCenter[group_?groupQ] :=
	Module[
		{res = group, gens},
		
		gens = Check[GroupGenerators[group], $Failed];
		If[gens === $Failed, Return @ $Failed];
		
		Do[
			res = GroupIntersection[res,
				GroupCentralizer[group, g]];
			If[GroupOrder[res] == 1, Break[]],
			{g, gens}];
		
		res]

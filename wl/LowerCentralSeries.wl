(* ::Package:: *)

Get[FileNameJoin[{DirectoryName[$InputFileName], "Helpers.wl"}]];
Get[FileNameJoin[{DirectoryName[$InputFileName], "NormalClosure.wl"}]];


LowerCentralSeries // ClearAll;


LowerCentralSeries[group_?groupQ] :=
	Module[
		{gg, cur, next, series, cgens},
		
		gg = Check[DeleteCases[GroupGenerators[group], id], $Failed];
		If[gg === $Failed, Return @ $Failed];
		cur = mk[gg];
		series = {group};
		
		While[GroupOrder[cur] > 1,
			cgens = Flatten[Table[comm[h, g], {h, GroupGenerators[cur]}, {g, gg}]];
			next = NormalClosure[gg, cgens];
			If[GroupOrder[next] === GroupOrder[cur], Break[]];
			AppendTo[series, next];
			cur = next];
			
		series]

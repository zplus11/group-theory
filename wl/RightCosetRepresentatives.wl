(* ::Package:: *)

Get[FileNameJoin[{DirectoryName[$InputFileName], "Helpers.wl"}]];


RightCosetRepresentatives // ClearAll;


RightCosetRepresentatives::InvalidSubgroup =
	"`2` is not a subgroup of `1`.";


RightCosetRepresentatives::Huge =
	"The index `1` exceeds the limit `2`; enumeration would not finish. Pass a larger limit to override.";


RightCosetRepresentatives::Slow =
	"The index `1` is large; enumeration may take a while.";


Options[RightCosetRepresentatives] =
	{"EnumerationLimit" -> 10 ^ 6};


RightCosetRepresentatives[group_?groupQ, subgroup_?groupQ, opts : OptionsPattern[]] :=
	Module[
		{idx, d, subgroupgens},
		
		subgroupgens = GroupGenerators[subgroup];
		If[\[Not] subQ[group, subgroupgens],
			Message[RightCosetRepresentatives::InvalidSubgroup, group, subgroup];
			Return[$Failed]];
		
		idx = index[group, subgroup];
		If[idx > OptionValue["EnumerationLimit"],
			Message[RightCosetRepresentatives::Huge, idx, OptionValue["EnumerationLimit"]];
			Return[$Failed]];
		If[idx > 10^5, Message[RightCosetRepresentatives::Slow, idx]];
		
		d = cosetData[group, subgroup]]


RightCosetRepresentatives[group_?groupQ, subgroup : {_List | _Cycles ..}, opts : OptionsPattern[]] :=
	RightCosetRepresentatives[group, PermutationGroup[subgroup], opts]

(* ::Package:: *)

Get[FileNameJoin[{DirectoryName[$InputFileName], "Helpers.wl"}]];


MinimalGeneratingGroup // ClearAll;


MinimalGeneratingGroup[group_?groupQ] :=
	Module[
		{gens = GroupGenerators[group], gs, h, i = 1},
		
		gs = gens;
		While[i <= Length @ gs,
			h = PermutationGroup[Delete[gs, i]];
			If[GroupElementQ[h, gs[[i]]],
				gs = Delete[gs, i],
				i++]];
		
		If[Length[gs] < Length[gens], (* if there is any difference *)
			PermutationGroup[gs], (* return the new group *)
			group]] (* otherwise the old *)

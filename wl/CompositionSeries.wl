(* ::Package:: *)

Get[FileNameJoin[{DirectoryName[$InputFileName], "Helpers.wl"}]];
Get[FileNameJoin[{DirectoryName[$InputFileName], "DerivedSubgroup.wl"}]];
Get[FileNameJoin[{DirectoryName[$InputFileName], "NormalClosure.wl"}]];


CompositionSeries // ClearAll;
$exactLimit = 2 10^5;


CompositionSeries::Unverified =
	"A primitive perfect factor of order `1` was assumed simple.";


CompositionSeries::BadLift =
	"Could not lift a subgroup through the quotient map.";


CompositionSeries[group_?groupQ /; MemberQ[$sporadicHeads, Head[group]]] := {group, triv}


CompositionSeries::Unverified =
	"A primitive perfect factor of order `1` was assumed simple.";
CompositionSeries::BadLift =
	"Could not lift a subgroup through the quotient map.";


CompositionSeries[group_?groupQ /; MemberQ[$sporadicHeads, Head[group]]] := {group, triv}
CompositionSeries[group_?groupQ] :=
	Module[
		{der, orbs, blocks, subgroup, ker, gens, hs, hhs, series},
		
		series = Which[
			GroupOrder[group] == 1, {group},
			(der = derived[group]; GroupOrder[der] < GroupOrder[group]),
				Join[Most[refine[group, der]], CompositionSeries[der]],
			True,
				orbs = movedOrbits[group];
				blocks = If[Length[orbs] > 1,
					List /@ First[orbs],
					blockSystem[group, First[orbs]]];
				If[blocks === None,
					leaf[group],
					{subgroup, ker, gens, hs} = imageAction[group, blocks];
					hhs = CompositionSeries[subgroup];
					Join[{group}, liftGroup[#, subgroup, ker, gens, hs] & /@
						Rest[Most[hhs]], CompositionSeries[ker]]]];
		
		simp /@ ReplacePart[series, 1 -> group]]

(* ::Package:: *)

Get[FileNameJoin[{DirectoryName[$InputFileName], "Helpers.wl"}]];


GroupTransitiveQ // ClearAll;


GroupTransitiveQ[group_?groupQ, domain_List, k_Integer] /;
	1 <= k <= Length @ domain :=
		Module[
			{n = Length @ domain, pts = Take[domain, k]},
			
			(* the group must preserve the domain:--- *)
			SubsetQ[domain, Flatten @ GroupOrbits[group, domain]] &&
			(* orbit of one k-tuple has full size n!/(n-k)! *)
			GroupOrder[group] == n!/(n - k)! * GroupOrder[GroupStabilizer[group, pts]]]


GroupTransitiveQ[group_?groupQ, domain_List] :=
	GroupTransitiveQ[group, domain, 1]


GroupTransitiveQ[group_?groupQ, k_Integer] :=
	GroupTransitiveQ[group, Range @ PermutationMax @ group, k]


GroupTransitiveQ[group_?groupQ] :=
	GroupTransitiveQ[group, 1]

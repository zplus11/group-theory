(* ::Package:: *)

Get[FileNameJoin[{DirectoryName[$InputFileName], "Helpers.wl"}]];


TransitiveGroupQ // ClearAll;


TransitiveGroupQ[group_?groupQ, domain_List, k_Integer] /; 1 <= k <= Length @ domain :=
	Module[
		{n = Length @ domain, pts = Take[domain, k]},
		
		(* the group must preserve the domain:--- *)
		SubsetQ[domain, Flatten @ GroupOrbits[group, domain]] &&
		(* orbit of one k-tuple has full size n!/(n-k)! *)
		GroupOrder[group] == n!/(n - k)! * GroupOrder[GroupStabilizer[group, pts]]]
TransitiveGroupQ[group_?groupQ, domain_List] :=
	TransitiveGroupQ[group, domain, 1]
TransitiveGroupQ[group_?groupQ, k_Integer] :=
	TransitiveGroupQ[group, Range @ PermutationMax @ group, k]
TransitiveGroupQ[group_?groupQ] :=
	TransitiveGroupQ[group, 1]

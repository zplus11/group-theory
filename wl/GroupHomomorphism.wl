(* ::Package:: *)

Get[FileNameJoin[{DirectoryName[$InputFileName], "Helpers.wl"}]];


GroupHomomorphism // ClearAll;


GroupHomomorphism::subset =
	"Images `1` do not all belong to the codomain.";
GroupHomomorphism::invgen =
	"Expected `1` generator images but got `2`.";
GroupHomomorphism::vgen =
	"Images `1` do not specify a valid group homomorphism.";


GroupHomomorphism[g1_?groupQ, g2_?groupQ, f_List] /; \[Not]
	MatchQ[GroupGenerators[g1], {Cycles[_] ..}] :=
	Return[$Failed]
GroupHomomorphism[g1_?groupQ, g2_?groupQ, f_List] /;
	Length[f] != Length@GroupGenerators[g1] :=
	(Message[GroupHomomorphism::invgen, Length@GroupGenerators[g1],
		Length[f]]; $Failed)
GroupHomomorphism[g1_?groupQ, g2_?groupQ, f_List] /; \[Not]
	AllTrue[f, GroupElementQ[g2, #] &] :=
	(Message[GroupHomomorphism::subset, f]; $Failed)
GroupHomomorphism[g1_?groupQ, g2_?groupQ, f_List] /; \[Not]
	validGeneratorsQ[g1, f] :=
	(Message[GroupHomomorphism::vgen, f]; $Failed)


GroupHomomorphism /:
	GroupHomomorphism[g1_?groupQ, g2_?groupQ, f_List]["DomainGroup"] :=
		g1


GroupHomomorphism /:
	GroupHomomorphism[g1_?groupQ, g2_?groupQ, f_List]["CodomainGroup"] :=
		g2


GroupHomomorphism /:
	GroupHomomorphism[g1_?groupQ, g2_?groupQ, f_List]["ImageGroup"] :=
		PermutationGroup[DeleteDuplicates@f]


GroupHomomorphism /: (h : GroupHomomorphism[g1_?groupQ, g2_?groupQ, f_List])[
	"InjectiveQ"] :=
		GroupOrder[g1] == GroupOrder[h["ImageGroup"]]


GroupHomomorphism /: (h : GroupHomomorphism[g1_?groupQ, g2_?groupQ, f_List])[
	"SurjectiveQ"] :=
		GroupOrder[g2] == GroupOrder[h["ImageGroup"]]


GroupHomomorphism /: (h : GroupHomomorphism[g1_?groupQ, g2_?groupQ, f_List])[
	"IsomorphismQ"] :=
		GroupOrder[g1] == GroupOrder[h["ImageGroup"]] == GroupOrder[g2]


GroupHomomorphism /: (h : GroupHomomorphism[g1_?groupQ, g2_?groupQ, f_List])[
	"KernelGroup"] :=
		Module[
			{images, gens, m1, m2, graphGroup},
			
			gens = GroupGenerators[g1];
			images = h /@ gens;
			(* maximum integer in the supports *)
			m1 = Max[Cases[gens, _Integer, Infinity], 0];
			m2 = Max[Cases[images, _Integer, Infinity], 0];
			(* shift images so they operate on a completely separate set of points: *)
			images = images /. c_Integer :> c + m1;
			graphGroup = PermutationGroup[
				MapThread[PermutationProduct, {gens, images}] (* gen of \[CapitalGamma] *)];
			PermutationGroup[GroupGenerators[
				GroupStabilizer[graphGroup, Range[m1 + 1, m1 + m2]]]]]


GroupHomomorphism /:
	GroupHomomorphism[g1_?groupQ, g2_?groupQ, f_List]["Properties"] :=
	{"DomainGroup", "CodomainGroup", "KernelGroup", "ImageGroup", "InjectiveQ",
		"SurjectiveQ", "IsomorphismQ", "Properties"}


GroupHomomorphism /:
	Normal[h : GroupHomomorphism[g1_?groupQ, g2_?groupQ, f_List]] :=
	AssociationThread[GroupElements[g1], h /@ GroupElements[g1]]


GroupHomomorphism /:
	GroupHomomorphism[g1_?groupQ, g2_?groupQ, f_List][x : (_Cycles | _List)] :=
	Module[
		{to},
		
		to = GroupElementToWord[g1, x];
		If[to === {},
			Cycles[{}],
			Apply[PermutationProduct,
				PermutationPower[Part[f, Abs[#]], Sign[#]] & /@ to]]]


GroupHomomorphism /:
	GroupHomomorphism[g1_?groupQ, g2_?groupQ, f_Association] :=
	GroupHomomorphism[g1, g2, f /@ GroupGenerators[g1]]


GroupHomomorphism[g_?groupQ, f : (_List | _Association)] :=
	GroupHomomorphism[g, g, f]


GroupHomomorphism /:
	MakeBoxes[h : GroupHomomorphism[g1_?groupQ, g2_?groupQ, f_List], form_] :=
	BoxForm`ArrangeSummaryBox["GroupHomomorphism", h,
		Graphics[{
				EdgeForm[Black],
				FaceForm[LightBlue],
				Rectangle[],
				Text[Style["H", Black, 14], {0.5, 0.5}]
			}, ImageSize -> {30, 30}],
		{BoxForm`SummaryItem[{"Domain: ", g1}],
			BoxForm`SummaryItem[{"Codomain: ", g2}]},
		{BoxForm`SummaryItem[{"Injective: ", h["InjectiveQ"]}],
			BoxForm`SummaryItem[{"Surjective: ", h["SurjectiveQ"]}]}, form,
		"Interpretable" -> Automatic]

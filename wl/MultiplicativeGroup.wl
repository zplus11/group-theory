(* ::Package:: *)

MultiplicativeGroup // ClearAll;


MultiplicativeGroup::nnarg = 
	"The argument `1` is not greater than or equal to one.";


MultiplicativeGroup[n_Integer] :=
	If[n < 1,
		Message[MultiplicativeGroup::nnarg, n];
			$Failed,
		AbelianGroup @ factorUn[n]]

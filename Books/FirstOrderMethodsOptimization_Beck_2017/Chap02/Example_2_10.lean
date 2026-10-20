module

public import ReasLib.Analysis.Convex.SupportFunction

section

variable {n : ℕ} [Nonempty (Fin n)] (y : Fin n → ℝ)

/- Example 2.10: the support function of the unit simplex is the supremum of its coordinates. -/
#check (_root_.support_function_unit_simplex_eq_coordinate_max y :
  SupportFunction.support_function (stdSimplex ℝ (Fin n)) (dotProductEquiv ℝ (Fin n) y) =
    ⨆ i : Fin n, (y i : EReal))

/- Under the original nonempty assumption, this coordinate supremum is the finite maximum
over `Finset.univ`. -/
#check (((_root_.support_function_unit_simplex_eq_coordinate_max y).trans
  (Finset.sup'_univ_eq_ciSup (fun i : Fin n ↦ (y i : EReal))).symm) :
  SupportFunction.support_function (stdSimplex ℝ (Fin n)) (dotProductEquiv ℝ (Fin n) y) =
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (y i : EReal)))

end

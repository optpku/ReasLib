module

public import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_9
public import ReasLib.Analysis.Convex.SupportFunction

/- Proposition 2.13: for the unit simplex `Δ_n = stdSimplex ℝ (Fin n)` in `ℝ^n`, the support
function at the Euclidean-dual vector corresponding to `y` is the supremum, equivalently the
maximum, of the coordinates of `y`. -/
#check (_root_.support_function_unit_simplex_eq_coordinate_max :
  ∀ {n : ℕ} (y : Fin n → ℝ),
    _root_.support_function (stdSimplex ℝ (Fin n)) (dotProductEquiv ℝ (Fin n) y) =
      ⨆ i : Fin n, (y i : EReal))

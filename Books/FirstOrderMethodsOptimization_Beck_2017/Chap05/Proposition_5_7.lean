module

public import ReasLib.Analysis.InnerProductSpace.UnitBall
public import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_1

variable {n : ℕ}

/- Proposition 5.7: the function `x ↦ √(1 + ‖x‖²)` on Euclidean `ℝ^n` is globally
`1`-smooth with respect to the Euclidean norm. -/
#check (sqrt_one_add_sq_norm_is_l_smooth_innerProductSpace :
  is_l_smooth_on
    (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.sqrt (1 + ‖x‖ ^ (2 : ℕ)))
    Set.univ 1)

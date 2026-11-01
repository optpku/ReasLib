import FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_59
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_60
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable (h : E → ℝ) (C : Set E) (ell_h eps : PosReal) (x0 : C) (k : Nat)
variable [IsConvexLipschitzConstrainedMinimizationProblem h C (PosReal.toNNReal ell_h)]

/- The internal paired recursion storing both the constrained S-FISTA state
`(x^(k-1), x^k, t_k)` and the textbook extrapolated point `y^k`. -/
private def source0_constrainedSFistaTextbookStateAndY
    (eps : PosReal) (x0 : C) : ℕ → FISTAState E × E
  | 0 =>
      ({ xPrev := x0
         xCur := x0
         tCur := 1 }, x0)
  | k + 1 =>
      let (state, yk) := source0_constrainedSFistaTextbookStateAndY eps x0 k
      let tNext := fista_momentum_update state.tCur
      let xNext := constrained_s_fista_next_iterate h C ell_h eps yk
      let nextState : FISTAState E :=
        { xPrev := state.xCur
          xCur := xNext
          tCur := tNext }
      let yNext := xNext + ((state.tCur - 1) / tNext) • (xNext - state.xCur)
      (nextState, yNext)

/- Algorithm 10.60. For a constrained convex Lipschitz problem `min { h(x) | x ∈ C }`,
an accuracy parameter `ε > 0`, and an initial feasible point `x^0 ∈ C`, the source-facing
projected S-FISTA recursion is the state sequence whose internal companion recursion stores both
the state `(x^(k-1), x^k, t_k)` and the textbook extrapolated point `y^k`. It starts from
`y^0 = x^0`, `t_0 = 1`, uses the source parameters `μ = ε / ell_h^2` and
`L̃ = ell_h^2 / ε`, and evolves by
`x^(k+1) = P_C (prox_(μ h) (y^k))`,
`t_(k+1) = (1 + √(1 + 4 t_k^2)) / 2`, and
`y^(k+1) = x^(k+1) + ((t_k - 1) / t_(k+1)) • (x^(k+1) - x^k)`. -/
end

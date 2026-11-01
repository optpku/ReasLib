import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap12.Proposition_12_8.Duplication
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_10
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_3
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_6
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_17
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_4
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_8
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap12.Proposition_12_7
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

universe u

open scoped BigOperators

section

variable {E : Type u}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- Definition 12.17 is `source-facing`: for the finite-sum model
`min_x {f x + ∑ i : Fin p, g i x}`, the textbook introduces the block dual objective
`q(y) = -f*(∑ i, y_i) - ∑ i, g_i*(-y_i)`, its optimal value `q_opt`, and the corresponding
optimal dual set `Λ*`.

The `core/canonical` Chapter 12 owner is still Definition 12.4's
`dual_based_proximal_gradient_lagrange_dual_objective_primal`, specialized to the separable block
sum `PiLp.separableSum g` and the diagonal duplication operator `dual_block_duplication E p`.
The public API here should therefore expose the source-facing block objective and value directly on
the block space `Fin p → E`, together with the canonical optimal-set owner defined from `IsMaxOn`,
with only a bridge theorem back to the Chapter 12.4 owner. -/

/- Definition 12.17: the block dual objective
`q(y) = -f*(∑ i, y_i) - ∑ i, g_i*(-y_i)` for the finite-sum dual block proximal-gradient model. -/
end




section

variable {E : Type u}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- Proof sketch: unfold `dual_block_proximal_gradient_dual_optimal_set`; membership is
-- definitionally the `IsMaxOn` condition for the block dual objective on all of `E^p`.
/- Membership in the block dual optimal set means being a global maximizer of the dual objective
`q`. -/
section

variable [FiniteDimensional ℝ E]

theorem source0_lagrange_dual_objective_primal_eq_dual_objective
    {p : ℕ} (f : E → EReal) (g : Fin p → E → EReal)
    (hg_proper : ∀ i : Fin p, IsProperExtendedRealFunction (g i))
    (y : PiLp (2 : ENNReal) (fun _ : Fin p ↦ E)) :
    dual_based_proximal_gradient_lagrange_dual_objective_primal f
      (PiLp.separableSum g) (source0_dual_block_duplication E p) y =
      q(f, g) y := by
  -- Route correction: keep the Chapter 12.4 owner intact and bridge only the adjoint and
  -- separable-conjugate terms to the textbook block formula.
  rw [dual_based_proximal_gradient_lagrange_dual_objective_primal_apply,
    dual_block_proximal_gradient_dual_objective_apply]
  -- The two bridge lemmas exactly match the source proof: the duplication adjoint sums the blocks,
  -- and the conjugate of the separable sum splits coordinatewise.
  rw [source0_dual_block_duplication_linear_adjoint_apply,
    conjugate_function_primal_separableSum_neg_eq_sum (g := g) hg_proper]

end

end

@[inherit_doc source0_lagrange_dual_objective_primal_eq_dual_objective]
notation "source0_dual_block_proximal_gradient_lagrange_dual_objective_primal_eq_dual_objective" => source0_lagrange_dual_objective_primal_eq_dual_objective

import ReasLib.Analysis.Convex.Subdifferential.InnerProduct
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_12
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_4
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Algorithm_8_3
import ReasLib.MergeRecovery.PrivateAccess

universe u

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- Algorithm 8.3 is `source-facing` in the constrained first-order API. The canonical owner data
for the projection step is the chapter map `metricProjection`, and the canonical owner for a chosen
Euclidean subgradient is `innerProductSubdifferentialAt`. Since the iterate is projected back onto the
feasible set at every step, the recursive sequence is most naturally valued in the subtype `C`. -/

/- Algorithm 8.3: for a nonempty closed convex feasible set `C`, a feasible initial point `x0`,
stepsizes `t_k`, and a rule `g` selecting a subgradient direction at each current feasible
iterate, the projected subgradient method generates the sequence
`x^{k+1} = P_C (x^k - t_k g_k(x^k))`. -/
def source0_projected_subgradient_method_is_admissible
    (f : E → ℝ) (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C) (g : ℕ → C → E) (t : ℕ → ℝ) (x0 : C) : Prop :=
  ∀ k,
    g k (projected_subgradient_method C hC_nonempty hC_closed hC_convex g t x0 k) ∈
        innerProductSubdifferentialAt f
          (projected_subgradient_method C hC_nonempty hC_closed hC_convex g t x0 k) ∧
      0 < t k

-- Proof sketch: unfold the recursive definition of `projected_subgradient_method` at `0`.
/- The projected-subgradient sequence starts at the prescribed feasible initial point. -/
theorem source0_projected_subgradient_method_subgradient_mem
    {f : E → ℝ} {C : Set E} {hC_nonempty : C.Nonempty} {hC_closed : IsClosed C}
    {hC_convex : Convex ℝ C} {g : ℕ → C → E} {t : ℕ → ℝ} {x0 : C}
    (h : source0_projected_subgradient_method_is_admissible f C hC_nonempty hC_closed hC_convex g t x0)
    (k : ℕ) :
    g k (projected_subgradient_method C hC_nonempty hC_closed hC_convex g t x0 k) ∈
      innerProductSubdifferentialAt f
        (projected_subgradient_method C hC_nonempty hC_closed hC_convex g t x0 k) := by
  -- The admissibility predicate stores subgradient membership as its first component.
  exact (h k).1

-- Proof sketch: unfold `projected_subgradient_method_is_admissible` and read off the positivity
-- clause at the index `k`.
/- Under the admissibility condition, every stepsize in the projected subgradient method is
strictly positive. -/
theorem source0_projected_subgradient_method_stepsize_pos
    {f : E → ℝ} {C : Set E} {hC_nonempty : C.Nonempty} {hC_closed : IsClosed C}
    {hC_convex : Convex ℝ C} {g : ℕ → C → E} {t : ℕ → ℝ} {x0 : C}
    (h : source0_projected_subgradient_method_is_admissible f C hC_nonempty hC_closed hC_convex g t x0)
    (k : ℕ) :
    0 < t k := by
  -- The admissibility predicate stores strict stepsize positivity as its second component.
  exact (h k).2

end

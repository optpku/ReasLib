module

public import ReasLib.Analysis.Convex.Perspective.FiniteSum
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

open scoped BigOperators

namespace ERealFunction

/-- The scalar entropy generator is `t ↦ t log t` on the positive half-line and `+∞`
elsewhere. -/
noncomputable def relativeEntropyGenerator : ℝ → EReal :=
  fun t ↦ if 0 < t then ((t * Real.log t : ℝ) : EReal) else ⊤

/-- A real-height epigraph point of the scalar entropy generator has positive argument and
height at least `t log t`. -/
private lemma mem_realEpigraph_relativeEntropyGenerator_iff {t r : ℝ} :
    (t, r) ∈ realEpigraph relativeEntropyGenerator ↔ 0 < t ∧ t * Real.log t ≤ r := by
  by_cases ht : 0 < t
  · rw [mem_realEpigraph, relativeEntropyGenerator, ite_eq_left ht, EReal.coe_le_coe_iff]
    exact (and_iff_right ht).symm
  · simp [relativeEntropyGenerator, ht]

/-- The scalar entropy generator never takes the value `-∞`. -/
private lemma relativeEntropyGenerator_ne_bot (t : ℝ) :
    relativeEntropyGenerator t ≠ ⊥ := by
  by_cases ht : 0 < t
  · rw [relativeEntropyGenerator, ite_eq_left ht]
    exact EReal.coe_ne_bot (t * Real.log t)
  · simp [relativeEntropyGenerator, ht]

/-- The scalar entropy generator has convex real-height epigraph. -/
theorem convex_realEpigraph_relativeEntropyGenerator :
    Convex ℝ (realEpigraph relativeEntropyGenerator) := by
  refine (convex_iff_forall_pos).2 ?_
  intro p hp q hq a b ha hb hab
  rcases p with ⟨x, ξ⟩
  rcases q with ⟨y, η⟩
  rw [mem_realEpigraph_relativeEntropyGenerator_iff] at hp hq
  change (a * x + b * y, a * ξ + b * η) ∈ realEpigraph relativeEntropyGenerator
  rw [mem_realEpigraph_relativeEntropyGenerator_iff]
  refine ⟨add_pos (mul_pos ha hp.1) (mul_pos hb hq.1), ?_⟩
  -- The derivative log t + 1 increases on the positive half-line. The real convexity theorem
  -- on the nonnegative half-line supplies the Jensen inequality at these positive endpoints.
  have hmulLog :
      (a * x + b * y) * Real.log (a * x + b * y) ≤
        a * (x * Real.log x) + b * (y * Real.log y) :=
    Real.convexOn_mul_log.2
      (show x ∈ Set.Ici (0 : ℝ) from hp.1.le)
      (show y ∈ Set.Ici (0 : ℝ) from hq.1.le)
      ha.le hb.le hab
  exact hmulLog.trans (add_le_add (mul_le_mul_of_nonneg_left hp.2 ha.le)
    (mul_le_mul_of_nonneg_left hq.2 hb.le))

/-- Relative entropy on pairs of real vectors indexed by `Fin N`, given by the coordinate
perspective sum of the scalar entropy generator. -/
noncomputable def relativeEntropy (N : ℕ) :
    ((Fin N → ℝ) × (Fin N → ℝ)) → EReal :=
  coordinatePerspectiveSum (Fin N) relativeEntropyGenerator

/-- When every coordinate of both vectors is strictly positive, relative entropy is the sum
`∑ i, x i * log (x i / y i)`. -/
theorem relativeEntropy_apply_of_pos (N : ℕ) (x y : Fin N → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    relativeEntropy N (x, y) =
      ∑ i, ((x i * Real.log (x i / y i) : ℝ) : EReal) := by
  rw [relativeEntropy, coordinatePerspectiveSum_apply_of_pos (Fin N) relativeEntropyGenerator x y hy]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hdiv_pos : 0 < x i / y i := div_pos (hx i) (hy i)
  rw [relativeEntropyGenerator, ite_eq_left hdiv_pos, ← EReal.coe_mul, ← mul_assoc,
    mul_div_cancel₀ _ (hy i).ne']

/-- Relative entropy is `+∞` if either vector has a nonpositive coordinate. -/
theorem relativeEntropy_apply_of_not_pos (N : ℕ) (x y : Fin N → ℝ)
    (h : ¬ ((∀ i, 0 < x i) ∧ (∀ i, 0 < y i))) : relativeEntropy N (x, y) = ⊤ := by
  by_cases hy : ∀ i, 0 < y i
  · obtain ⟨i, hxi⟩ := not_forall.mp (fun hx ↦ h ⟨hx, hy⟩)
    rw [relativeEntropy,
      coordinatePerspectiveSum_apply_of_pos (Fin N) relativeEntropyGenerator x y hy]
    let term (j : Fin N) (z : Fin N → ℝ) : EReal :=
      (y j : EReal) * relativeEntropyGenerator (z j / y j)
    have hterm_ne_bot (j : Fin N) (z : Fin N → ℝ) : term j z ≠ ⊥ := by
      dsimp only [term]
      rw [EReal.mul_ne_bot]
      exact ⟨Or.inl (EReal.coe_ne_bot (y j)), Or.inr (relativeEntropyGenerator_ne_bot _),
        Or.inl (EReal.coe_ne_top (y j)), Or.inl (EReal.coe_nonneg.mpr (hy j).le)⟩
    have hterm_top : term i x = ⊤ := by
      have hdiv : ¬ 0 < x i / y i := not_lt.mpr (div_nonpos_of_nonpos_of_nonneg
        (le_of_not_gt hxi) (hy i).le)
      dsimp only [term]
      rw [relativeEntropyGenerator, ite_eq_right hdiv, EReal.coe_mul_top_of_pos (hy i)]
    change (∑ j, term j x) = ⊤
    by_contra hsum_ne_top
    have hsum : x ∈ effective_domain (fun z ↦ ∑ j, term j z) :=
      mem_effective_domain_iff_ne_top.mpr hsum_ne_top
    have hi := (mem_effectiveDomain_finset_sumOn_iff_forall term Finset.univ
      (fun j _ z ↦ hterm_ne_bot j z) x).mp hsum i (Finset.mem_univ i)
    exact (mem_effective_domain_iff_ne_top.mp hi) hterm_top
  · rw [relativeEntropy, coordinatePerspectiveSum, ite_eq_right hy]

/-- On pairs of real vectors indexed by `Fin N`, relative entropy has a jointly convex real-height
epigraph. It is the logarithmic sum on the strictly positive orthant and `+∞` elsewhere. -/
theorem convex_realEpigraph_relativeEntropy (N : ℕ) :
    Convex ℝ (realEpigraph (relativeEntropy N)) :=
  convex_coordinatePerspectiveSum (Fin N) relativeEntropyGenerator
    relativeEntropyGenerator_ne_bot convex_realEpigraph_relativeEntropyGenerator

end ERealFunction

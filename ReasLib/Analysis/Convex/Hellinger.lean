/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Perspective.FiniteSum
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Data.EReal.BigOperators

/-!
# Hellinger entropy and divergence

The Hellinger entropy is `(√t - 1)^2` for positive `t` and positive infinity
otherwise. Summing its coordinate perspectives gives the Hellinger divergence,
the sum of squared differences of coordinate square roots on strictly positive
pairs of vectors. Both functions have convex real-height epigraphs.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 8.
-/

@[expose] public section

open scoped BigOperators

namespace ERealFunction

/-- The Hellinger entropy integrand `t ↦ |√t - 1|²` on `(0, +∞)`, extended by `+∞` on
`(-∞, 0]`. -/
noncomputable def hellingerEntropy : ℝ → EReal :=
  fun t ↦
    if 0 < t then
      ((|Real.sqrt t - 1| ^ 2 : ℝ) : EReal)
    else
      ⊤

-- Proof sketch: unfold `hellingerEntropy` and simplify the defining `if` using the hypothesis
-- `0 < t`.
/-- On positive inputs, the Hellinger entropy is `|√t - 1|²`. -/
@[simp] theorem hellingerEntropy_apply_of_pos {t : ℝ} (ht : 0 < t) :
    hellingerEntropy t = ((|Real.sqrt t - 1| ^ 2 : ℝ) : EReal) := by
  -- The positive branch of the definition is exactly the real-valued Hellinger integrand.
  simp [hellingerEntropy, ht]

-- Proof sketch: unfold `hellingerEntropy` and simplify the defining `if` using `¬ 0 < t`,
-- obtained from the hypothesis `t ≤ 0`.
/-- On nonpositive inputs, the Hellinger entropy is `+∞`. -/
@[simp] theorem hellingerEntropy_apply_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    hellingerEntropy t = ⊤ := by
  -- Outside the positive half-line, the extended-valued definition is forced to `⊤`.
  simp [hellingerEntropy, not_lt_of_ge ht]

/-- A real-height epigraph point of the Hellinger entropy has positive argument and height
at least `|√t - 1|²`. -/
private lemma mem_realEpigraph_hellingerEntropy_iff {t r : ℝ} :
    (t, r) ∈ realEpigraph hellingerEntropy ↔ 0 < t ∧ |Real.sqrt t - 1| ^ 2 ≤ r := by
  constructor
  · intro h
    rw [mem_realEpigraph] at h
    by_cases ht : 0 < t
    · constructor
      · exact ht
      · have h' : (((|Real.sqrt t - 1| ^ 2 : ℝ) : EReal)) ≤ (r : EReal) := by
          -- On the positive branch, the `EReal` inequality is just the cast of the real bound.
          simpa [hellingerEntropy, ht] using h
        exact_mod_cast h'
    · have htop := h
      -- If `t` is not positive, the function value is `⊤`, which no real height dominates.
      simp [hellingerEntropy, ht] at htop
  · rintro ⟨ht, htr⟩
    rw [mem_realEpigraph]
    have h' : (((|Real.sqrt t - 1| ^ 2 : ℝ) : EReal)) ≤ (r : EReal) := by
      -- Cast the real inequality into `EReal` before returning to the positive branch.
      exact_mod_cast htr
    simpa [hellingerEntropy, ht] using h'

/-- The scalar Hellinger entropy never takes the value `-∞`. -/
private theorem hellingerEntropy_ne_bot (t : ℝ) :
    hellingerEntropy t ≠ ⊥ := by
  by_cases ht : 0 < t
  · -- On the positive branch, the value is represented by a real number.
    rw [hellingerEntropy_apply_of_pos ht]
    exact EReal.coe_ne_bot _
  · -- On the complementary branch, the value is `⊤`.
    simp [hellingerEntropy, ht]

/-- Multiplying the scalar Hellinger entropy by a positive real weight
still avoids `-∞`. -/
private theorem scaled_hellingerEntropy_ne_bot {y t : ℝ} (hy : 0 < y) :
    (y : EReal) * hellingerEntropy t ≠ ⊥ := by
  -- A positive finite scalar times a value in `]-∞,+∞]` cannot create `-∞`.
  rw [EReal.mul_ne_bot]
  refine ⟨Or.inl (EReal.coe_ne_bot y), Or.inr (hellingerEntropy_ne_bot t),
    Or.inl (EReal.coe_ne_top y), Or.inl (EReal.coe_nonneg.mpr hy.le)⟩

/-- On the positive half-line, the real branch
`t ↦ |√t - 1|²` is convex. -/
private theorem convexOn_hellingerEntropy_branch :
    ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ |Real.sqrt t - 1| ^ 2) := by
  have hsqrt : ConcaveOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ Real.sqrt t) := by
    -- Restrict the standard concavity of `sqrt` on `[0, +∞)` to the open positive half-line.
    exact (Real.strictConcaveOn_sqrt.concaveOn).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
  have hnegsqrt : ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ -Real.sqrt t) := hsqrt.neg
  have hscaled : ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ (2 : ℝ) * (-Real.sqrt t)) := by
    -- Scaling a convex function by a nonnegative coefficient preserves convexity.
    simpa only [smul_eq_mul] using
      ConvexOn.smul (show 0 ≤ (2 : ℝ) by norm_num) hnegsqrt
  have hid : ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ t) := convexOn_id (convex_Ioi 0)
  have hsum : ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ t + (2 : ℝ) * (-Real.sqrt t)) :=
    hid.add hscaled
  have hfinal : ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ t + (2 : ℝ) * (-Real.sqrt t) + 1) :=
    hsum.add_const 1
  refine hfinal.congr ?_
  intro t ht
  -- On `Set.Ioi 0`, the square expands to `t - 2 * √t + 1`, which is the convex decomposition.
  change t + 2 * (-Real.sqrt t) + 1 = |Real.sqrt t - 1| ^ 2
  rw [sq_abs, sub_sq, Real.sq_sqrt (show 0 ≤ t from le_of_lt ht)]
  ring

/-- The Hellinger entropy has convex real-height epigraph on `ℝ × ℝ`. -/
theorem convex_realEpigraph_hellingerEntropy :
    Convex ℝ (realEpigraph hellingerEntropy) := by
  refine (convex_iff_forall_pos).2 ?_
  intro p hp q hq a b ha hb hab
  rcases p with ⟨x, ξ⟩
  rcases q with ⟨y, η⟩
  rw [mem_realEpigraph_hellingerEntropy_iff] at hp hq
  change (a * x + b * y, a * ξ + b * η) ∈ realEpigraph hellingerEntropy
  rw [mem_realEpigraph_hellingerEntropy_iff]
  constructor
  · exact add_pos (mul_pos ha hp.1) (mul_pos hb hq.1)
  · have hbranch :
        |Real.sqrt (a * x + b * y) - 1| ^ 2 ≤
          a * |Real.sqrt x - 1| ^ 2 + b * |Real.sqrt y - 1| ^ 2 :=
      convexOn_hellingerEntropy_branch.2 hp.1 hq.1 ha.le hb.le hab
    have hheight :
        a * |Real.sqrt x - 1| ^ 2 + b * |Real.sqrt y - 1| ^ 2 ≤ a * ξ + b * η := by
      -- The endpoint epigraph bounds scale and add because the coefficients are nonnegative.
      exact add_le_add (mul_le_mul_of_nonneg_left hp.2 ha.le)
        (mul_le_mul_of_nonneg_left hq.2 hb.le)
    -- The scalar convexity inequality and the endpoint heights yield the barycenter inequality.
    exact le_trans hbranch hheight

/-- The Hellinger divergence on the canonical `Fin N → ℝ` model of `ℝ^N × ℝ^N`, given by the sum
`∑ i |√(x i) - √(y i)|²` on the strictly positive orthant and by `+∞` otherwise. -/
noncomputable def hellingerDivergence (N : ℕ) : ((Fin N → ℝ) × (Fin N → ℝ)) → EReal :=
  fun p ↦
    if ∀ i, 0 < p.1 i ∧ 0 < p.2 i then
      ((∑ i, |Real.sqrt (p.1 i) - Real.sqrt (p.2 i)| ^ 2 : ℝ) : EReal)
    else
      ⊤

-- Proof sketch: unfold `hellingerDivergence` and simplify the defining `if` using the positivity
-- hypothesis on every coordinate of `x` and `y`.
/-- On the strictly positive orthant, the Hellinger divergence is the finite sum
`∑ i |√(x i) - √(y i)|²`. -/
@[simp] theorem hellingerDivergence_apply_of_pos (N : ℕ) (x y : Fin N → ℝ)
    (hxy : ∀ i, 0 < x i ∧ 0 < y i) :
    hellingerDivergence N (x, y) =
      ((∑ i, |Real.sqrt (x i) - Real.sqrt (y i)| ^ 2 : ℝ) : EReal) := by
  -- On the positive orthant, the definition reduces to its explicit finite sum.
  simp [hellingerDivergence, hxy]

/-- For positive `x` and `y`, scaling the Hellinger integrand at `x / y` by `y` gives
the squared difference of their square roots. -/
private lemma mul_hellingerEntropy_div_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y * |Real.sqrt (x / y) - 1| ^ 2 = |Real.sqrt x - Real.sqrt y| ^ 2 := by
  have hy_sqrt_ne : Real.sqrt y ≠ 0 := Real.sqrt_ne_zero'.2 hy
  rw [sq_abs, sq_abs, Real.sqrt_div hx.le]
  calc
    y * (Real.sqrt x / Real.sqrt y - 1) ^ 2 =
        (Real.sqrt y) ^ 2 * (Real.sqrt x / Real.sqrt y - 1) ^ 2 := by
      rw [Real.sq_sqrt hy.le]
    _ = (Real.sqrt x - Real.sqrt y) ^ 2 := by
      field_simp [hy_sqrt_ne]

/-- The Hellinger divergence is the coordinate perspective sum associated with the Hellinger
entropy. -/
theorem hellingerDivergence_eq_coordinatePerspectiveSum (N : ℕ) :
    hellingerDivergence N = coordinatePerspectiveSum (Fin N) hellingerEntropy := by
  funext p
  rcases p with ⟨x, y⟩
  by_cases hy : ∀ i, 0 < y i
  · by_cases hx : ∀ i, 0 < x i
    · rw [hellingerDivergence_apply_of_pos N x y (fun i ↦ ⟨hx i, hy i⟩)]
      rw [coordinatePerspectiveSum_apply_of_pos (Fin N) hellingerEntropy x y hy]
      calc
        ((∑ i, |Real.sqrt (x i) - Real.sqrt (y i)| ^ 2 : ℝ) : EReal) =
            ∑ i, ((|Real.sqrt (x i) - Real.sqrt (y i)| ^ 2 : ℝ) : EReal) :=
          EReal.coe_finsetSum Finset.univ _
        _ = ∑ i, (y i : EReal) * hellingerEntropy (x i / y i) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [hellingerEntropy_apply_of_pos (div_pos (hx i) (hy i)), ← EReal.coe_mul,
            mul_hellingerEntropy_div_eq (hx i) (hy i)]
    · have hxy : ¬ ∀ i, 0 < x i ∧ 0 < y i := fun h ↦ hx (fun i ↦ (h i).1)
      obtain ⟨i, hxi⟩ := not_forall.mp hx
      rw [hellingerDivergence, ite_eq_right hxy,
        coordinatePerspectiveSum_apply_of_pos (Fin N) hellingerEntropy x y hy]
      let term (j : Fin N) (z : Fin N → ℝ) : EReal :=
        (y j : EReal) * hellingerEntropy (z j / y j)
      have hterm_top : term i x = ⊤ := by
        change (y i : EReal) * hellingerEntropy (x i / y i) = ⊤
        rw [hellingerEntropy_apply_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hxi) (hy i).le),
          EReal.coe_mul_top_of_pos (hy i)]
      -- All summands avoid `⊥`, so a finite sum would force every summand to be finite.
      change ⊤ = ∑ j, term j x
      symm
      by_contra hsum_ne_top
      have hsum : x ∈ effective_domain (fun z ↦ ∑ j, term j z) :=
        mem_effective_domain_iff_ne_top.mpr hsum_ne_top
      have hi := (mem_effectiveDomain_finset_sumOn_iff_forall term Finset.univ
        (fun j _ _ ↦ scaled_hellingerEntropy_ne_bot (hy j)) x).mp hsum i (Finset.mem_univ i)
      exact (mem_effective_domain_iff_ne_top.mp hi) hterm_top
  · have hxy : ¬ ∀ i, 0 < x i ∧ 0 < y i := fun h ↦ hy (fun i ↦ (h i).2)
    rw [hellingerDivergence, ite_eq_right hxy, coordinatePerspectiveSum, ite_eq_right hy]

/-- The Hellinger divergence on pairs of real vectors indexed by `Fin N` has a jointly convex
real-height epigraph. It is the sum of squared differences of square roots on the strictly
positive orthant and is `+∞` elsewhere. -/
theorem convex_realEpigraph_hellingerDivergence (N : ℕ) :
    Convex ℝ (realEpigraph (hellingerDivergence N)) := by
  rw [hellingerDivergence_eq_coordinatePerspectiveSum]
  exact convex_coordinatePerspectiveSum (Fin N) hellingerEntropy
    hellingerEntropy_ne_bot convex_realEpigraph_hellingerEntropy

end ERealFunction

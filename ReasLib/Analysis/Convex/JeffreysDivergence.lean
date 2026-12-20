/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Perspective.FiniteSum
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Jeffreys divergence

On pairs of strictly positive real vectors, the Jeffreys divergence sums
`(xᵢ - yᵢ) (log xᵢ - log yᵢ)` over the coordinates. Its value is
`+∞` outside this domain. It is the coordinatewise sum of perspectives
of the convex scalar generator `t ↦ (t - 1) log t` on the positive ray,
which gives joint convexity of the real epigraph.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces*, Chapter 8.
-/

@[expose] public section

open scoped BigOperators

namespace ERealFunction

/-- The scalar kernel `t ↦ (t - 1) log t` on the positive half-line, extended by `+∞` on
`(-∞, 0]`. -/
noncomputable def jeffreysGenerator : ℝ → EReal :=
  fun t ↦ if 0 < t then (((t - 1) * Real.log t : ℝ) : EReal) else ⊤

-- Proof sketch: unfold `jeffreysGenerator` and simplify the defining `if` using the
-- positivity hypothesis on `t`.
/-- On the positive half-line, `jeffreysGenerator` is exactly `(t - 1) log t`. -/
theorem jeffreysGenerator_apply_of_pos {t : ℝ} (ht : 0 < t) :
    jeffreysGenerator t = (((t - 1) * Real.log t : ℝ) : EReal) := by
  -- On `Ioi 0`, the extended-valued definition reduces to its real branch.
  simp [jeffreysGenerator, ht]

/-- Real-height epigraph membership for the scalar logarithmic-difference
kernel is exactly strict positivity together with the corresponding real inequality. -/
private lemma mem_realEpigraph_jeffreysGenerator_iff {t r : ℝ} :
    (t, r) ∈ realEpigraph jeffreysGenerator ↔
      0 < t ∧ (t - 1) * Real.log t ≤ r := by
  by_cases ht : 0 < t
  · rw [mem_realEpigraph, jeffreysGenerator_apply_of_pos ht, EReal.coe_le_coe_iff]
    exact (and_iff_right ht).symm
  · simp [jeffreysGenerator, ht]

/-- The scalar logarithmic-difference kernel never takes the value
`-∞`. -/
private theorem jeffreysGenerator_ne_bot (t : ℝ) :
    jeffreysGenerator t ≠ ⊥ := by
  by_cases ht : 0 < t
  · -- On the positive branch the value is a real number, hence not `-∞`.
    rw [jeffreysGenerator_apply_of_pos ht]
    exact EReal.coe_ne_bot _
  · -- On the nonpositive branch the value is `⊤`.
    simp [jeffreysGenerator, ht]

/-- Multiplying the scalar kernel by a positive real weight still avoids
`-∞`. -/
private theorem scaled_jeffreysGenerator_ne_bot {y t : ℝ} (hy : 0 < y) :
    (y : EReal) * jeffreysGenerator t ≠ ⊥ := by
  by_cases ht : 0 < t
  · -- In the positive branch the weighted value is still represented by a real number.
    rw [jeffreysGenerator_apply_of_pos ht, ← EReal.coe_mul]
    exact EReal.coe_ne_bot _
  · -- In the nonpositive branch the kernel is `⊤`, and a positive finite weight preserves `⊤`.
    rw [jeffreysGenerator, ite_eq_right ht, EReal.coe_mul_top_of_pos hy]
    simp

/-- The positive-weighted scalar kernel written in perspective form
matches the coordinate logarithmic-difference summand. -/
private lemma mul_jeffreysGenerator_div_formula {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y * (((x / y) - 1) * Real.log (x / y)) =
      (x - y) * (Real.log x - Real.log y) := by
  have hscale : y * (x / y - 1) = x - y := by
    -- Clearing the positive denominator isolates the elementary affine factor.
    field_simp [hy.ne']
  calc
    y * (((x / y) - 1) * Real.log (x / y))
        = (y * (x / y - 1)) * Real.log (x / y) := by ring
    _ = (x - y) * Real.log (x / y) := by rw [hscale]
    _ = (x - y) * (Real.log x - Real.log y) := by
          rw [Real.log_div hx.ne' hy.ne']

-- Proof sketch: on `Ioi 0`, rewrite `(t - 1) log t` as `t log t - log t`, combine the convexity
-- of `t ↦ t log t` with the concavity of `log`, and then translate the positive-branch inequality
-- back to the extended-valued epigraph.
/-- The scalar logarithmic-difference kernel has convex real-height
epigraph. -/
private theorem convex_realEpigraph_jeffreysGenerator :
    Convex ℝ (realEpigraph jeffreysGenerator) := by
  have hmul_log : ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ t * Real.log t) :=
    Real.convexOn_mul_log.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
  have hkernel' : ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ t * Real.log t - Real.log t) :=
    hmul_log.sub strictConcaveOn_log_Ioi.concaveOn
  have hkernel : ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ (t - 1) * Real.log t) := by
    -- On the positive half-line, the scalar kernel is `t log t - log t`.
    have hformula : (fun t : ℝ ↦ (t - 1) * Real.log t) =
        (fun t : ℝ ↦ t * Real.log t - Real.log t) := by
      funext t
      rw [sub_mul, one_mul]
    rw [hformula]
    exact hkernel'
  refine (convex_iff_forall_pos).2 ?_
  intro p hp q hq a b ha hb hab
  rcases p with ⟨x, ξ⟩
  rcases q with ⟨y, η⟩
  rw [mem_realEpigraph_jeffreysGenerator_iff] at hp hq
  change (a * x + b * y, a * ξ + b * η) ∈ realEpigraph jeffreysGenerator
  rw [mem_realEpigraph_jeffreysGenerator_iff]
  constructor
  · exact add_pos (mul_pos ha hp.1) (mul_pos hb hq.1)
  · have hkernel_bound :
        (a * x + b * y - 1) * Real.log (a * x + b * y) ≤
          a * ((x - 1) * Real.log x) + b * ((y - 1) * Real.log y) :=
      hkernel.2 (show x ∈ Set.Ioi (0 : ℝ) from hp.1)
        (show y ∈ Set.Ioi (0 : ℝ) from hq.1) ha.le hb.le hab
    have hheight :
        a * ((x - 1) * Real.log x) + b * ((y - 1) * Real.log y) ≤ a * ξ + b * η := by
      -- The endpoint epigraph inequalities scale and add because the coefficients are
      -- nonnegative.
      exact add_le_add (mul_le_mul_of_nonneg_left hp.2 ha.le)
        (mul_le_mul_of_nonneg_left hq.2 hb.le)
    -- The scalar convexity bound and the endpoint heights give the epigraph inequality.
    exact le_trans hkernel_bound hheight

/-- The Jeffreys divergence
`(x, y) ↦ ∑ i, (x i - y i) * (log (x i) - log (y i))`
on the positive orthant of `(Fin N → ℝ) × (Fin N → ℝ)`, extended by `+∞` elsewhere. -/
noncomputable def jeffreysDivergence (N : ℕ) :
    ((Fin N → ℝ) × (Fin N → ℝ)) → EReal :=
  fun p ↦
    if ∀ i, 0 < p.1 i ∧ 0 < p.2 i then
      ∑ i, (((p.1 i - p.2 i) * (Real.log (p.1 i) - Real.log (p.2 i)) : ℝ) : EReal)
    else
      ⊤

-- Proof sketch: unfold `jeffreysDivergence` and simplify the defining `if` using the
-- coordinatewise positivity hypotheses on `x` and `y`.
/-- If every coordinate of `x` and `y` is positive, then
`jeffreysDivergence N (x, y)` is the finite sum
`∑ i, (x i - y i) * (log (x i) - log (y i))`. -/
theorem jeffreysDivergence_apply_of_pos (N : ℕ) (x y : Fin N → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    jeffreysDivergence N (x, y) =
      ∑ i, (((x i - y i) * (Real.log (x i) - Real.log (y i)) : ℝ) : EReal) := by
  -- On the positive orthant, the extended-valued definition reduces to its explicit finite sum.
  simp [jeffreysDivergence, hx, hy]

-- Proof sketch: for positive coordinates rewrite
-- `(x i - y i) * (log (x i) - log (y i)) = y i * ((x i / y i - 1) * log (x i / y i))`
-- using `Real.log_div`; if some coordinate of `y` is nonpositive both sides are `+∞`, and if some
-- coordinate of `x` is nonpositive while `y` stays positive, the corresponding scalar kernel term
-- in `coordinatePerspectiveSum` is already `+∞`.
/-- The coordinate logarithmic-difference function is the coordinate perspective sum of the scalar
Jeffreys generator, including where the divergence is `+∞`. -/
theorem jeffreysDivergence_eq_coordinatePerspectiveSum (N : ℕ) :
    jeffreysDivergence N =
      coordinatePerspectiveSum (Fin N) jeffreysGenerator := by
  funext p
  rcases p with ⟨x, y⟩
  by_cases hy : ∀ i, 0 < y i
  · by_cases hx : ∀ i, 0 < x i
    · -- On the strictly positive orthant, both functions reduce to the same coordinate formula.
      rw [jeffreysDivergence_apply_of_pos N x y hx hy]
      rw [coordinatePerspectiveSum_apply_of_pos (Fin N) jeffreysGenerator x y hy]
      refine Finset.sum_congr rfl ?_
      intro i _
      have hdiv_pos : 0 < x i / y i := div_pos (hx i) (hy i)
      rw [jeffreysGenerator_apply_of_pos hdiv_pos, ← EReal.coe_mul]
      -- The scalar perspective weight matches the coordinate logarithmic-difference summand.
      exact congrArg (fun r : ℝ ↦ ((r : ℝ) : EReal))
        (mul_jeffreysGenerator_div_formula (hx i) (hy i)).symm
    · have hxy : ¬ ∀ i, 0 < x i ∧ 0 < y i := by
        intro h
        exact hx (fun i ↦ (h i).1)
      obtain ⟨i, hxi⟩ := not_forall.mp hx
      rw [jeffreysDivergence, ite_eq_right hxy]
      rw [coordinatePerspectiveSum_apply_of_pos (Fin N) jeffreysGenerator x y hy]
      have hdiv_nonpos : x i / y i ≤ 0 := by
        exact div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hxi) (hy i).le
      let term (j : Fin N) (z : Fin N → ℝ) : EReal :=
        (y j : EReal) * jeffreysGenerator (z j / y j)
      have hterm_top : term i x = ⊤ := by
        -- A nonpositive ratio lands in the `+∞` branch of the scalar kernel.
        dsimp only [term]
        rw [jeffreysGenerator, ite_eq_right (not_lt_of_ge hdiv_nonpos),
          EReal.coe_mul_top_of_pos (hy i)]
      change ⊤ = ∑ j, term j x
      symm
      by_contra hsum_ne_top
      have hsum : x ∈ effective_domain (fun z ↦ ∑ j, term j z) :=
        mem_effective_domain_iff_ne_top.mpr hsum_ne_top
      have hi := (mem_effectiveDomain_finset_sumOn_iff_forall term Finset.univ
        (fun j _ z ↦ scaled_jeffreysGenerator_ne_bot (t := z j / y j) (hy j)) x).mp
        hsum i (Finset.mem_univ i)
      exact (mem_effective_domain_iff_ne_top.mp hi) hterm_top
  · have hxy : ¬ ∀ i, 0 < x i ∧ 0 < y i := by
      intro hxy
      exact hy (fun i ↦ (hxy i).2)
    -- If some coordinate of `y` is nonpositive, both definitions are already `+∞`.
    simp [jeffreysDivergence, coordinatePerspectiveSum, hy, hxy]

/-- The Jeffreys divergence on pairs of real vectors indexed by `Fin N` has a jointly convex
real-height epigraph. It is the sum of `(x i - y i) * (log (x i) - log (y i))` on the strictly
positive orthant and `+∞` elsewhere. -/
theorem convex_realEpigraph_jeffreysDivergence (N : ℕ) :
    Convex ℝ (realEpigraph (jeffreysDivergence N)) := by
  rw [jeffreysDivergence_eq_coordinatePerspectiveSum]
  exact convex_coordinatePerspectiveSum (Fin N) jeffreysGenerator
    jeffreysGenerator_ne_bot convex_realEpigraph_jeffreysGenerator

end ERealFunction

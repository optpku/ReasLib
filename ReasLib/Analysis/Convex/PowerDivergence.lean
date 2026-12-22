/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Perspective.FiniteSum
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.EReal.BigOperators
import Mathlib.Tactic.Ring

/-!
# Power perspective divergence

The scalar generator is the real power on the strictly positive half-line, extended
by positive infinity elsewhere. The divergence sums the perspectives of this
generator over a finite index type. On strictly positive vectors its terms are
`yᵢ (xᵢ / yᵢ)^α`, and a nonpositive entry of either vector makes the divergence
infinite. For exponents at least one, its real-height epigraph is jointly convex.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces* (2017), Chapter 8.
-/

@[expose] public section

open scoped BigOperators

namespace ERealFunction

/-- The scalar power generator `t ↦ t^α` on `]0,+∞[` extended by `+∞` on `]-∞,0]`. -/
noncomputable def rpowGenerator (α : ℝ) : ℝ → EReal :=
  fun t ↦ if 0 < t then ((t ^ α : ℝ) : EReal) else ⊤

-- Proof sketch: unfold `rpowGenerator` and simplify the defining `if` using `0 < t`.
/-- On the positive half-line, `rpowGenerator α` evaluates to `t ^ α`. -/
@[simp] theorem rpowGenerator_apply_of_pos {α t : ℝ} (ht : 0 < t) :
    rpowGenerator α t = ((t ^ α : ℝ) : EReal) := by
  -- On `Set.Ioi 0`, the extended-valued definition reduces to the real power branch.
  simp [rpowGenerator, ht]

-- Proof sketch: unfold `rpowGenerator` and simplify the defining `if` using `¬ 0 < t`,
-- obtained from `t ≤ 0`.
/-- On the nonpositive half-line, `rpowGenerator α` evaluates to `+∞`. -/
@[simp] theorem rpowGenerator_apply_of_nonpos {α t : ℝ} (ht : t ≤ 0) :
    rpowGenerator α t = ⊤ := by
  -- Outside the positive half-line, the defining `if` forces the value to be `+∞`.
  simp [rpowGenerator, not_lt_of_ge ht]

/-- The real-height epigraph of the scalar power generator consists of pairs `(t, r)`
with `t > 0` and `t ^ α ≤ r`. -/
private lemma mem_realEpigraph_rpowGenerator_iff {α t r : ℝ} :
    (t, r) ∈ realEpigraph (rpowGenerator α) ↔ 0 < t ∧ t ^ α ≤ r := by
  constructor
  · intro h
    rw [mem_realEpigraph] at h
    by_cases ht : 0 < t
    · constructor
      · exact ht
      · have h' : (((t ^ α : ℝ) : EReal)) ≤ (r : EReal) := by
          -- On the positive branch, the `EReal` inequality is just the cast of the real bound.
          simpa [rpowGenerator, ht] using h
        exact_mod_cast h'
    · have htop := h
      -- If `t` is not positive, the scalar generator is `⊤`, which no real height can dominate.
      simp [rpowGenerator, ht] at htop
  · rintro ⟨ht, htr⟩
    rw [mem_realEpigraph]
    have h' : (((t ^ α : ℝ) : EReal)) ≤ (r : EReal) := by
      -- Cast the real inequality into `EReal` before returning to the positive branch.
      exact_mod_cast htr
    simpa [rpowGenerator, ht] using h'

/-- The scalar power generator never takes the value `-∞`. -/
private theorem rpowGenerator_ne_bot (α : ℝ) (t : ℝ) :
    rpowGenerator α t ≠ ⊥ := by
  by_cases ht : 0 < t
  · -- On the positive branch the value is a real number, hence not `-∞`.
    rw [rpowGenerator_apply_of_pos ht]
    exact EReal.coe_ne_bot _
  · -- On the complementary branch the value is `⊤`.
    simp [rpowGenerator, ht]

-- Proof sketch: apply the canonical one-variable convexity result `convexOn_rpow` for
-- `t ↦ t ^ α` on `Set.Ici 0` when `1 ≤ α`, restrict it to `Set.Ioi 0`, and then identify the
-- extension by `+∞` outside `Set.Ioi 0` in the real-height epigraph.
/-- The scalar power generator has convex real-height epigraph for exponents `α ≥ 1`. -/
theorem convex_realEpigraph_rpowGenerator (α : ℝ) (hα : 1 ≤ α) :
    Convex ℝ (realEpigraph (rpowGenerator α)) := by
  refine (convex_iff_forall_pos).2 ?_
  intro p hp q hq a b ha hb hab
  rcases p with ⟨x, ξ⟩
  rcases q with ⟨y, η⟩
  rw [mem_realEpigraph_rpowGenerator_iff] at hp hq
  change (a * x + b * y, a * ξ + b * η) ∈ realEpigraph (rpowGenerator α)
  rw [mem_realEpigraph_rpowGenerator_iff]
  constructor
  · -- Strict positivity of the scalar argument is preserved by convex combinations.
    exact add_pos (mul_pos ha hp.1) (mul_pos hb hq.1)
  · have hpower :
        (a * x + b * y) ^ α ≤ a * x ^ α + b * y ^ α :=
      (convexOn_rpow hα).2
        (show x ∈ Set.Ici (0 : ℝ) from hp.1.le)
        (show y ∈ Set.Ici (0 : ℝ) from hq.1.le)
        ha.le hb.le hab
    have hheight :
        a * x ^ α + b * y ^ α ≤ a * ξ + b * η := by
      -- The endpoint epigraph inequalities scale and add because the coefficients are
      -- nonnegative.
      exact add_le_add (mul_le_mul_of_nonneg_left hp.2 ha.le)
        (mul_le_mul_of_nonneg_left hq.2 hb.le)
    -- The branchwise convexity of `t ↦ t ^ α` and the endpoint height bounds yield the barycenter
    -- epigraph inequality.
    exact le_trans hpower hheight

/-- For any real exponent `α`, the power perspective divergence is
`(x, y) ↦ ∑ i, x i ^ α * y i ^ (1 - α)` on the positive orthant of a finite family, extended by
`+∞` outside that orthant. Specializing `ι` to `Fin N` recovers the canonical coordinate model of
`ℝ^N × ℝ^N`. -/
noncomputable def powerPerspectiveDivergence (ι : Type*) [Fintype ι] (α : ℝ) :
    ((ι → ℝ) × (ι → ℝ)) → EReal :=
  coordinatePerspectiveSum ι (rpowGenerator α)

-- Proof sketch: unfold `powerPerspectiveDivergence` as the coordinate perspective sum attached to
-- `rpowGenerator α`; on the strictly positive orthant, rewrite each coordinate term
-- `y i * (x i / y i) ^ α` as `x i ^ α * y i ^ (1 - α)`.
/-- On the strictly positive orthant, the power perspective divergence is the finite sum
`∑ i, x i ^ α * y i ^ (1 - α)`. -/
theorem powerPerspectiveDivergence_apply_of_pos (ι : Type*) [Fintype ι] (α : ℝ) (x y : ι → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    powerPerspectiveDivergence ι α (x, y) =
      ((∑ i, (x i) ^ α * (y i) ^ (1 - α) : ℝ) : EReal) := by
  rw [powerPerspectiveDivergence]
  rw [coordinatePerspectiveSum_apply_of_pos ι (rpowGenerator α) x y hy]
  calc
    ∑ i, (y i : EReal) * rpowGenerator α (x i / y i)
        = ∑ i, ((y i * (x i / y i) ^ α : ℝ) : EReal) := by
            -- Each coordinate stays on the positive branch of `rpowGenerator`.
            refine Finset.sum_congr rfl ?_
            intro i hi
            have hdiv_pos : 0 < x i / y i := div_pos (hx i) (hy i)
            rw [rpowGenerator_apply_of_pos hdiv_pos, EReal.coe_mul]
    _ = ((∑ i, y i * (x i / y i) ^ α : ℝ) : EReal) := by
          -- Repackage the finite `EReal` sum as the cast of a real sum.
          symm
          exact EReal.coe_finsetSum Finset.univ (fun i ↦ y i * (x i / y i) ^ α)
    _ = ((∑ i, (x i) ^ α * (y i) ^ (1 - α) : ℝ) : EReal) := by
          have hsum_real :
              (∑ i, y i * (x i / y i) ^ α : ℝ) =
                ∑ i, (x i) ^ α * (y i) ^ (1 - α) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            calc
              y i * (x i / y i) ^ α
                  = y i * (x i ^ α / y i ^ α) := by
                      rw [Real.div_rpow (hx i).le (hy i).le α]
              _ = y i * (x i ^ α * (y i ^ α)⁻¹) := by
                    rw [div_eq_mul_inv]
              _ = (x i) ^ α * (y i * (y i ^ α)⁻¹) := by
                    ring
              _ = (x i) ^ α * (y i / y i ^ α) := by
                    rw [div_eq_mul_inv]
              _ = (x i) ^ α * (y i) ^ (1 - α) := by
                    have hy_rpow :
                        y i / y i ^ α = (y i) ^ (1 - α) := by
                      simpa [Real.rpow_one] using (Real.rpow_sub (hy i) 1 α).symm
                    rw [hy_rpow]
          exact congrArg (fun r : ℝ ↦ (r : EReal)) hsum_real

/-- For every real exponent, the power perspective divergence is `+∞` if either vector has a
nonpositive coordinate. -/
theorem powerPerspectiveDivergence_apply_of_not_pos (ι : Type*) [Fintype ι] (α : ℝ)
    (x y : ι → ℝ) (h : ¬ ((∀ i, 0 < x i) ∧ (∀ i, 0 < y i))) :
    powerPerspectiveDivergence ι α (x, y) = ⊤ := by
  by_cases hy : ∀ i, 0 < y i
  · obtain ⟨i, hxi⟩ := not_forall.mp (fun hx ↦ h ⟨hx, hy⟩)
    rw [powerPerspectiveDivergence,
      coordinatePerspectiveSum_apply_of_pos ι (rpowGenerator α) x y hy]
    let term (j : ι) (z : ι → ℝ) : EReal :=
      (y j : EReal) * rpowGenerator α (z j / y j)
    have hterm_ne_bot (j : ι) (z : ι → ℝ) : term j z ≠ ⊥ := by
      dsimp only [term]
      rw [EReal.mul_ne_bot]
      exact ⟨Or.inl (EReal.coe_ne_bot (y j)), Or.inr (rpowGenerator_ne_bot α _),
        Or.inl (EReal.coe_ne_top (y j)), Or.inl (EReal.coe_nonneg.mpr (hy j).le)⟩
    have hterm_top : term i x = ⊤ := by
      have hdiv : x i / y i ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hxi) (hy i).le
      dsimp only [term]
      rw [rpowGenerator_apply_of_nonpos hdiv, EReal.coe_mul_top_of_pos (hy i)]
    change (∑ j, term j x) = ⊤
    by_contra hsum_ne_top
    have hsum : x ∈ effective_domain (fun z ↦ ∑ j, term j z) :=
      mem_effective_domain_iff_ne_top.mpr hsum_ne_top
    have hi := (mem_effectiveDomain_finset_sumOn_iff_forall term Finset.univ
      (fun j _ z ↦ hterm_ne_bot j z) x).mp hsum i (Finset.mem_univ i)
    exact (mem_effective_domain_iff_ne_top.mp hi) hterm_top
  · rw [powerPerspectiveDivergence, coordinatePerspectiveSum, ite_eq_right hy]

/-- For `α ≥ 1`, the finite-index power perspective divergence has a jointly convex real-height
epigraph. It equals `∑ i, x i ^ α * y i ^ (1 - α)` on the strictly positive orthant and is
`+∞` elsewhere. -/
theorem convex_realEpigraph_powerPerspectiveDivergence (ι : Type*) [Fintype ι]
    (α : ℝ) (hα : 1 ≤ α) :
    Convex ℝ (realEpigraph (powerPerspectiveDivergence ι α)) :=
  convex_coordinatePerspectiveSum ι (rpowGenerator α)
    (rpowGenerator_ne_bot α) (convex_realEpigraph_rpowGenerator α hα)

end ERealFunction

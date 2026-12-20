/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Subdifferential.WithTop
public import ReasLib.Analysis.Convex.ClosedWithTopFunction
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Restricting and scaling vector subdifferentials

For a function with values in `WithTop ℝ`, extending a restriction by `+∞` outside
the constraint set converts the constrained subdifferential into a whole-space
subdifferential. For a closed convex function, the constrained and whole-space
subdifferentials agree at points interior to both the constraint set and the
effective domain. The constrained subdifferential of the zero function at an
interior point is the singleton zero, and positive scaling of a function scales
its whole-space subdifferential by the same factor.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 3.
-/

public section

universe u

open scoped Pointwise Topology WithTopConvexAnalysis

section

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace WithTopConvexAnalysis

/-- The unconstrained subdifferential is exactly the constrained
subdifferential on the effective domain. -/
lemma mem_subdifferential_iff_constrained_dom
    {f : V → WithTop ℝ} {x g : V} :
    g ∈ ∂ f(x) ↔ g ∈ ∂[dom f] f(x) := by
  -- The unconstrained and domain-constrained definitions only differ by a duplicated `x ∈ dom f`.
  rw [mem_subdifferential_iff, mem_constrainedSubdifferential_iff, IsSubgradientAt]
  constructor
  · rintro ⟨hx, hsupport⟩
    exact ⟨hx, hx, hsupport⟩
  · rintro ⟨_, hx, hsupport⟩
    exact ⟨hx, hsupport⟩

end WithTopConvexAnalysis

/-- Extending a function by `⊤` off `Q` turns ordinary subgradients into
constrained subgradients on `Q`, and conversely. -/
lemma mem_subdifferential_topExtension_iff_mem_constrainedSubdifferential
    {Q : Set V} [DecidablePred fun y : V ↦ y ∈ Q]
    {f : V → WithTop ℝ} {x g : V} :
    g ∈ ∂ (fun y ↦ if y ∈ Q then f y else ⊤)(x) ↔ g ∈ ∂[Q] f(x) := by
  rw [mem_subdifferential_iff, mem_constrainedSubdifferential_iff]
  constructor
  · rintro ⟨hxExt, hminorant⟩
    by_cases hxQ : x ∈ Q
    · have hxDom : x ∈ dom f := by
        simpa [hxQ] using hxExt
      refine ⟨hxQ, hxDom, ?_⟩
      intro y hyQ
      by_cases hyDom : y ∈ dom f
      · have hyExt : y ∈ dom (fun z ↦ if z ∈ Q then f z else ⊤) := by
          simpa [hyQ] using hyDom
        simpa [hxQ, hyQ] using hminorant hyExt
      · have hytop : f y = ⊤ := top_unique (le_of_not_gt hyDom)
        -- Outside `dom f`, the constrained inequality is automatic because the function is `⊤`.
        simp [hxQ, hyQ, hytop]
    · -- If the extension were finite at `x`, then `x` would have to belong to `Q`.
      exfalso
      simpa [hxQ] using hxExt
  · rintro ⟨hxQ, hxDom, hminorant⟩
    refine ⟨?_, ?_⟩
    · simpa [hxQ] using hxDom
    · intro y hyExt
      have hyQ : y ∈ Q := by
        by_contra hyQ
        exfalso
        simpa [hyQ] using hyExt
      have hyDom : y ∈ dom f := by
        simpa [hyQ] using hyExt
      -- On the effective domain of the extension, the constrained inequality is exactly the
      -- ordinary support inequality.
      simpa [hxQ, hyQ] using hminorant hyQ

/-- The subdifferential of a `⊤`-extension is exactly the corresponding
constrained subdifferential on the underlying feasible set. -/
lemma subdifferential_topExtension_eq_constrainedSubdifferential
    {Q : Set V} [DecidablePred fun y : V ↦ y ∈ Q]
    {f : V → WithTop ℝ} {x : V} :
    ∂ (fun y ↦ if y ∈ Q then f y else ⊤)(x) = ∂[Q] f(x) := by
  ext g
  exact mem_subdifferential_topExtension_iff_mem_constrainedSubdifferential

namespace WithTopConvexAnalysis

/-- Restricting the support inequality to a feasible set that still
contains an open neighborhood of `x` does not change the subdifferential there. -/
lemma constrainedSubdifferential_eq_of_mem_interior
    (f : V → WithTop ℝ) (hf : ClosedConvexFunction f)
    {Q : Set V} {x : V}
    (hxQ : x ∈ interior Q)
    (hx : x ∈ interior (dom f)) :
    ∂[Q] f(x) = ∂ f(x) := by
  ext g
  constructor
  · intro hg
    rw [mem_subdifferential_iff]
    rcases (mem_constrainedSubdifferential_iff.mp hg) with ⟨_, hxDom, hminorant⟩
    refine ⟨hxDom, ?_⟩
    intro y hy
    by_cases hyx : y = x
    · subst hyx
      simp [hxDom]
    rcases Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hxQ) with ⟨rQ, hrQ, hrQsub⟩
    rcases Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hx) with ⟨rD, hrD, hrDsub⟩
    let r : ℝ := min rQ rD
    have hr : 0 < r := by
      exact lt_min hrQ hrD
    let t : ℝ := min 1 (r / (2 * ‖y - x‖))
    let z : V := (1 - t) • x + t • y
    have hy_sub_ne : y - x ≠ 0 := sub_ne_zero.mpr hyx
    have hnorm_ne : ‖y - x‖ ≠ 0 := by
      intro hnorm
      have hinner : inner ℝ (y - x) (y - x) = 0 := by
        simpa [hnorm] using real_inner_self_eq_norm_sq (y - x)
      have hzero : y - x = 0 := inner_self_eq_zero.mp hinner
      exact hyx (sub_eq_zero.mp hzero)
    have hnorm_pos : 0 < ‖y - x‖ := lt_of_le_of_ne (norm_nonneg (y - x)) hnorm_ne.symm
    have ht_pos : 0 < t := by
      dsimp [t]
      exact lt_min zero_lt_one (div_pos hr (mul_pos zero_lt_two hnorm_pos))
    have ht_le_one : t ≤ 1 := by
      dsimp [t]
      exact min_le_left _ _
    have hz_eq : z - x = t • (y - x) := by
      dsimp [z, t]
      simp [sub_eq_add_neg, add_comm, add_left_comm, smul_add, add_smul]
    have hz_ball : z ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, hz_eq, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hmul :
          t * ‖y - x‖ ≤ (r / (2 * ‖y - x‖)) * ‖y - x‖ := by
        exact mul_le_mul_of_nonneg_right (min_le_right 1 (r / (2 * ‖y - x‖))) hnorm_pos.le
      have hhalf : (r / (2 * ‖y - x‖)) * ‖y - x‖ = r / 2 := by
        field_simp [hnorm_pos.ne']
      have hbound : t * ‖y - x‖ ≤ r / 2 := by
        calc
          t * ‖y - x‖ ≤ (r / (2 * ‖y - x‖)) * ‖y - x‖ := hmul
          _ = r / 2 := hhalf
      linarith
    have hzQ : z ∈ Q := by
      exact interior_subset (hrQsub (Metric.ball_subset_ball (min_le_left _ _) hz_ball))
    have hzDom : z ∈ dom f := by
      exact interior_subset (hrDsub (Metric.ball_subset_ball (min_le_right _ _) hz_ball))
    have hlocal_z : withTopRealPart f x + inner ℝ g (z - x) ≤ withTopRealPart f z := by
      have hineq :
          (((withTopRealPart f z : ℝ) : WithTop ℝ)) ≥
            (((withTopRealPart f x + inner ℝ g (z - x) : ℝ) : WithTop ℝ)) := by
        calc
          (((withTopRealPart f z : ℝ) : WithTop ℝ)) = f z := by
            rw [coe_withTopRealPart hzDom]
          _ ≥ f x + (inner ℝ g (z - x) : WithTop ℝ) := hminorant hzQ
          _ = (((withTopRealPart f x + inner ℝ g (z - x) : ℝ) : WithTop ℝ)) := by
                rw [← coe_withTopRealPart hxDom, WithTop.coe_add]
      exact_mod_cast hineq
    have hconv_z :
        withTopRealPart f z ≤
          (1 - t) * withTopRealPart f x + t * withTopRealPart f y := by
      -- Move the support inequality to a nearby feasible point `z`, then compare `f z` to the
      -- endpoint convex combination along the segment from `x` to `y`.
      simpa [z] using
        hf.convexOn_withTopRealPart.2 hxDom hy (sub_nonneg.mpr ht_le_one) ht_pos.le
          (by linarith)
    have hlocal_y : withTopRealPart f x + t * inner ℝ g (y - x) ≤ withTopRealPart f z := by
      simpa [hz_eq, real_inner_smul_right, mul_comm, mul_left_comm, mul_assoc] using hlocal_z
    have hscaled : t * (withTopRealPart f x + inner ℝ g (y - x)) ≤ t * withTopRealPart f y := by
      nlinarith
    have hreal : withTopRealPart f x + inner ℝ g (y - x) ≤ withTopRealPart f y := by
      nlinarith
    have hcoe :
        (((withTopRealPart f y : ℝ) : WithTop ℝ)) ≥
          (((withTopRealPart f x + inner ℝ g (y - x) : ℝ) : WithTop ℝ)) := by
      exact_mod_cast hreal
    calc
      f y = (((withTopRealPart f y : ℝ) : WithTop ℝ)) := by
        rw [coe_withTopRealPart hy]
      _ ≥ (((withTopRealPart f x + inner ℝ g (y - x) : ℝ) : WithTop ℝ)) := hcoe
      _ = f x + (inner ℝ g (y - x) : WithTop ℝ) := by
            rw [← coe_withTopRealPart hxDom, WithTop.coe_add]
  · intro hg
    rw [mem_subdifferential_iff] at hg
    rw [mem_constrainedSubdifferential_iff]
    rcases hg with ⟨hxDom, hminorant⟩
    refine ⟨interior_subset hxQ, hxDom, ?_⟩
    intro y hyQ
    by_cases hyDom : y ∈ dom f
    · exact hminorant hyDom
    · have hytop : f y = ⊤ := top_unique (le_of_not_gt hyDom)
      simp [hytop]

/-- At an interior feasible point, the constrained subdifferential of
the zero function is the singleton `{0}`. -/
lemma constrainedSubdifferential_zero_eq_singleton
    (Q : Set V) {x : V} (hx : x ∈ interior Q) :
    ∂[Q] (fun _ : V ↦ ((0 : ℝ) : WithTop ℝ))(x) = ({(0 : V)} : Set V) := by
  ext g
  constructor
  · intro hg
    by_cases hg_zero : g = 0
    · simp [hg_zero]
    rcases Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hx) with ⟨r, hr, hrsub⟩
    let α : ℝ := r / (2 * ‖g‖)
    have hnorm_ne : ‖g‖ ≠ 0 := by
      intro hnorm
      have hinner : inner ℝ g g = 0 := by
        simpa [hnorm] using real_inner_self_eq_norm_sq g
      have hzero : g = 0 := inner_self_eq_zero.mp hinner
      exact hg_zero hzero
    have hnorm_pos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) hnorm_ne.symm
    have hα : 0 < α := by
      dsimp [α]
      exact div_pos hr (mul_pos zero_lt_two hnorm_pos)
    have hy_norm : ‖x + α • g - x‖ < r := by
      have hnorm_eq : ‖x + α • g - x‖ = α * ‖g‖ := by
        calc
          ‖x + α • g - x‖ = ‖α • g‖ := by
            abel_nf
          _ = α * ‖g‖ := by
            rw [norm_smul, Real.norm_of_nonneg hα.le]
      rw [hnorm_eq]
      dsimp [α]
      have hcalc : (r / (2 * ‖g‖)) * ‖g‖ = r / 2 := by
        field_simp [hnorm_pos.ne']
      rw [hcalc]
      linarith
    have hy_ball : x + α • g ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm]
      simpa [sub_eq_add_neg, add_assoc] using hy_norm
    have hyQ : x + α • g ∈ Q := interior_subset (hrsub hy_ball)
    rcases (mem_constrainedSubdifferential_iff.mp hg) with ⟨_, _, hminorant⟩
    have hineq :
        (((0 : ℝ) : WithTop ℝ)) ≥
          ((inner ℝ g ((x + α • g) - x) : ℝ) : WithTop ℝ) := by
      simpa using hminorant hyQ
    have hreal : 0 ≥ α * ‖g‖ ^ 2 := by
      have hineq' : (0 : ℝ) ≥ inner ℝ g ((x + α • g) - x) := by
        exact_mod_cast hineq
      simpa [sub_eq_add_neg, real_inner_smul_right, real_inner_self_eq_norm_sq, α,
        mul_assoc] using hineq'
    have hpos : 0 < α * ‖g‖ ^ 2 := by
      positivity
    linarith
  · intro hg
    rcases Set.mem_singleton_iff.mp hg with rfl
    rw [mem_constrainedSubdifferential_iff]
    refine ⟨interior_subset hx, by simp, ?_⟩
    intro y hy
    simp

/-- A strictly positive scalar pulls out of the pointwise
subdifferential. -/
lemma subdifferential_pos_smul_eq
    (f : V → WithTop ℝ) {α : ℝ} (hα : 0 < α) {x : V} :
    ∂ (((α : WithTop ℝ) • f))(x) = α • ∂ f(x) := by
  ext g
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hα.ne']
  constructor
  · intro hg
    rw [mem_subdifferential_iff] at hg ⊢
    rcases hg with ⟨hxScaled, hminorant⟩
    have hx : x ∈ dom f :=
      (mem_dom_smul_iff_of_pos f hα).1 hxScaled
    refine ⟨hx, ?_⟩
    intro y hy
    have hyScaled : y ∈ dom (((α : WithTop ℝ) • f)) :=
      (mem_dom_smul_iff_of_pos f hα).2 hy
    have hineq :
        (((α * withTopRealPart f y : ℝ) : WithTop ℝ)) ≥
          (((α * withTopRealPart f x + inner ℝ g (y - x) : ℝ) : WithTop ℝ)) := by
      calc
        (((α * withTopRealPart f y : ℝ) : WithTop ℝ))
            = (((α : WithTop ℝ) • f) y) := by
                rw [Pi.smul_apply, smul_eq_mul, ← coe_withTopRealPart hy,
                  ← WithTop.coe_mul]
        _ ≥ (((α : WithTop ℝ) • f) x) + (inner ℝ g (y - x) : WithTop ℝ) := hminorant hyScaled
        _ = (((α * withTopRealPart f x + inner ℝ g (y - x) : ℝ) : WithTop ℝ)) := by
              rw [Pi.smul_apply, smul_eq_mul, ← coe_withTopRealPart hx,
                ← WithTop.coe_mul, WithTop.coe_add]
    have hreal : withTopRealPart f y ≥ withTopRealPart f x + inner ℝ (α⁻¹ • g) (y - x) := by
      have hrealScaled :
          α * withTopRealPart f y ≥ α * withTopRealPart f x + inner ℝ g (y - x) := by
        exact_mod_cast hineq
      have hrewrite :
          α * withTopRealPart f x + inner ℝ g (y - x) =
            α * (withTopRealPart f x + inner ℝ (α⁻¹ • g) (y - x)) := by
        rw [real_inner_smul_left]
        field_simp [hα.ne']
      rw [hrewrite] at hrealScaled
      nlinarith
    have hcoe :
        (((withTopRealPart f y : ℝ) : WithTop ℝ)) ≥
          (((withTopRealPart f x + inner ℝ (α⁻¹ • g) (y - x) : ℝ) : WithTop ℝ)) := by
      exact_mod_cast hreal
    calc
      f y = (((withTopRealPart f y : ℝ) : WithTop ℝ)) := by
        rw [coe_withTopRealPart hy]
      _ ≥ (((withTopRealPart f x + inner ℝ (α⁻¹ • g) (y - x) : ℝ) : WithTop ℝ)) := hcoe
      _ = f x + (inner ℝ (α⁻¹ • g) (y - x) : WithTop ℝ) := by
            rw [← coe_withTopRealPart hx, WithTop.coe_add]
  · intro hg
    rw [mem_subdifferential_iff] at hg ⊢
    rcases hg with ⟨hx, hminorant⟩
    have hxScaled : x ∈ dom (((α : WithTop ℝ) • f)) :=
      (mem_dom_smul_iff_of_pos f hα).2 hx
    refine ⟨hxScaled, ?_⟩
    intro y hyScaled
    have hy : y ∈ dom f :=
      (mem_dom_smul_iff_of_pos f hα).1 hyScaled
    have hineq :
        (((withTopRealPart f y : ℝ) : WithTop ℝ)) ≥
          (((withTopRealPart f x + inner ℝ (α⁻¹ • g) (y - x) : ℝ) : WithTop ℝ)) := by
      calc
        (((withTopRealPart f y : ℝ) : WithTop ℝ)) = f y := by
          rw [coe_withTopRealPart hy]
        _ ≥ f x + (inner ℝ (α⁻¹ • g) (y - x) : WithTop ℝ) := hminorant hy
        _ = (((withTopRealPart f x + inner ℝ (α⁻¹ • g) (y - x) : ℝ) : WithTop ℝ)) := by
              rw [← coe_withTopRealPart hx, WithTop.coe_add]
    have hreal :
        α * withTopRealPart f y ≥ α * withTopRealPart f x + inner ℝ g (y - x) := by
      have hrealBase :
          withTopRealPart f y ≥ withTopRealPart f x + inner ℝ (α⁻¹ • g) (y - x) := by
        exact_mod_cast hineq
      have hscaled :
          α * withTopRealPart f y ≥
            α * (withTopRealPart f x + inner ℝ (α⁻¹ • g) (y - x)) := by
        nlinarith
      have hrewrite :
          α * (withTopRealPart f x + inner ℝ (α⁻¹ • g) (y - x)) =
            α * withTopRealPart f x + inner ℝ g (y - x) := by
        rw [real_inner_smul_left]
        field_simp [hα.ne']
      rw [hrewrite] at hscaled
      exact hscaled
    have hcoe :
        (((α * withTopRealPart f y : ℝ) : WithTop ℝ)) ≥
          (((α * withTopRealPart f x + inner ℝ g (y - x) : ℝ) : WithTop ℝ)) := by
      exact_mod_cast hreal
    calc
      (((α : WithTop ℝ) • f) y) = (((α * withTopRealPart f y : ℝ) : WithTop ℝ)) := by
        rw [Pi.smul_apply, smul_eq_mul, ← coe_withTopRealPart hy, ← WithTop.coe_mul]
      _ ≥ (((α * withTopRealPart f x + inner ℝ g (y - x) : ℝ) : WithTop ℝ)) := hcoe
      _ = (((α : WithTop ℝ) • f) x) + (inner ℝ g (y - x) : WithTop ℝ) := by
            rw [Pi.smul_apply, smul_eq_mul, ← coe_withTopRealPart hx,
              ← WithTop.coe_mul, WithTop.coe_add]

end WithTopConvexAnalysis

end

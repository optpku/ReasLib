/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import ReasLib.Analysis.Convex.WithTopFunction
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded sublevel sets of strongly convex functions

In a finite-dimensional real normed space, every constrained sublevel set
of a real-valued function with positive strong-convexity modulus is bounded.
The proof reflects points about a relative interior point of a nonempty
sublevel set to obtain a local lower bound. Strong convexity along segments
from that point then gives a uniform bound on the distance to it.

## References

* Yurii Nesterov, *Lectures on Convex Optimization* (2018), Chapter 3.
-/

universe u

open Set

namespace StrongConvexOn

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The affine line map from `z` to `x0` at parameter two reflects `z` across `x0`. -/
private lemma lineMap_two_eq_reflectedPoint (x0 z : E) :
    AffineMap.lineMap z x0 (2 : ℝ) = (2 : ℝ) • x0 - z := by
  rw [AffineMap.lineMap_apply_module]
  have hzneg : (1 - (2 : ℝ)) • z = -z := by
    norm_num
  rw [hzneg]
  simp [sub_eq_add_neg, two_smul, add_assoc, add_comm]

/-- Reflecting a point in an affine span across a center in that span stays in the span. -/
private lemma reflectedPoint_mem_affineSpan {A : Set E} {x0 z : E}
    (hx0 : x0 ∈ affineSpan ℝ A) (hz : z ∈ affineSpan ℝ A) :
    (2 : ℝ) • x0 - z ∈ affineSpan ℝ A := by
  rw [← lineMap_two_eq_reflectedPoint]
  exact AffineMap.lineMap_mem (Q := affineSpan ℝ A) (2 : ℝ) hz hx0

/-- Reflecting a point across a center preserves the distance to that center. -/
private lemma dist_reflectedPoint_eq (x0 z : E) :
    dist ((2 : ℝ) • x0 - z) x0 = dist z x0 := by
  rw [dist_eq_norm, dist_eq_norm]
  have hreflect : (2 : ℝ) • x0 - z - x0 = -(z - x0) := by
    simp [sub_eq_add_neg, two_smul, add_assoc, add_left_comm, add_comm]
  rw [hreflect, norm_neg]

/-- The midpoint of a point and its reflection across `x0` is `x0`. -/
private lemma lineMap_reflectedPoint_half (x0 z : E) :
    AffineMap.lineMap z ((2 : ℝ) • x0 - z) (1 / 2 : ℝ) = x0 := by
  rw [AffineMap.lineMap_apply_module, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
    smul_sub, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
  abel

/-- Convexity turns an upper bound at a reflected point into a lower bound at the original point. -/
private lemma lowerBound_of_reflectedPoint
    {Q : Set E} {f : E → ℝ} {α : ℝ} {x0 z w : E}
    (hf_convex : ConvexOn ℝ Q f) (hzQ : z ∈ Q) (hwQ : w ∈ Q)
    (hmid : AffineMap.lineMap z w (1 / 2 : ℝ) = x0) (hwα : f w ≤ α) :
    2 * f x0 - α ≤ f z := by
  have hconv :
      f ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • w) ≤ (1 / 2 : ℝ) * f z + (1 / 2 : ℝ) * f w := by
    exact hf_convex.2 hzQ hwQ
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  have hmid' : (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • w = x0 := by
    have hmid0 : (1 - (1 / 2 : ℝ)) • z + (1 / 2 : ℝ) • w = x0 := by
      simpa [AffineMap.lineMap_apply_module] using hmid
    norm_num at hmid0 ⊢
    exact hmid0
  have hx0_convex : f x0 ≤ (1 / 2 : ℝ) * f z + (1 / 2 : ℝ) * f w := by
    rw [hmid'] at hconv
    exact hconv
  linarith

variable [FiniteDimensional ℝ E]

/-- A nonempty constrained sublevel set of a positive strongly convex objective has a center
and a positive radius with a finite lower bound on its intersection with the closed ball. -/
private lemma exists_localLowerBound_on_intrinsicClosedBall
    {Q : Set E} {f : E → ℝ} {μ α : ℝ}
    (hf : StrongConvexOn Q μ f) (hμ : 0 < μ)
    (hA_nonempty :
      (constrainedSublevelSet Q (((↑) : ℝ → WithTop ℝ) ∘ f) α).Nonempty) :
    ∃ x0 ∈ constrainedSublevelSet Q (((↑) : ℝ → WithTop ℝ) ∘ f) α,
      ∃ r > 0, ∃ m : ℝ,
        ∀ z : E,
          z ∈ constrainedSublevelSet Q (((↑) : ℝ → WithTop ℝ) ∘ f) α ∩
              Metric.closedBall x0 r →
            m ≤ f z := by
  let A : Set E := constrainedSublevelSet Q (((↑) : ℝ → WithTop ℝ) ∘ f) α
  have hf_convex : ConvexOn ℝ Q f := by
    simpa using (strongConvexOn_zero.mp (hf.mono hμ.le))
  have hA_eq : A = {x ∈ Q | f x ≤ α} := by
    -- Identify the constrained sublevel set of the lifted objective.
    ext x
    simp [A]
  have hA_convex : Convex ℝ A := by
    -- The strong-convex objective is convex, so its constrained real sublevel sets are convex.
    let B : Set E := {x ∈ Q | f x ≤ α}
    have hB_convex : Convex ℝ B := hf_convex.convex_le α
    simpa [hA_eq, B] using hB_convex
  obtain ⟨x0, hx0_intrinsic⟩ :
      (intrinsicInterior ℝ A).Nonempty :=
    Set.Nonempty.intrinsicInterior hA_convex hA_nonempty
  rcases mem_intrinsicInterior.mp hx0_intrinsic with ⟨x0', hx0'_int, rfl⟩
  let S : Set (affineSpan ℝ A) := ((↑) ⁻¹' A : Set (affineSpan ℝ A))
  have hx0A : (x0' : E) ∈ A := by
    simpa [S] using (interior_subset hx0'_int)
  have hS_nhds : S ∈ nhds x0' := mem_interior_iff_mem_nhds.mp hx0'_int
  rcases Metric.mem_nhds_iff.mp hS_nhds with ⟨ρ, hρ_pos, hρ_subset⟩
  refine ⟨(x0' : E), by simpa [A] using hx0A, ρ / 2, by positivity, 2 * f x0' - α, ?_⟩
  intro z hz
  rcases hz with ⟨hzA, hz_ball⟩
  let w : E := (2 : ℝ) • (x0' : E) - z
  have hw_mem_affineSpan : w ∈ affineSpan ℝ A := by
    exact reflectedPoint_mem_affineSpan x0'.property (subset_affineSpan ℝ A hzA)
  let w0 : affineSpan ℝ A := ⟨w, hw_mem_affineSpan⟩
  have hw0_ball : w0 ∈ Metric.ball x0' ρ := by
    rw [Metric.mem_ball]
    change dist ((2 : ℝ) • (x0' : E) - z) (x0' : E) < ρ
    rw [dist_reflectedPoint_eq]
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hz_ball) (half_lt_self hρ_pos)
  have hw0A : w ∈ A := by
    exact hρ_subset hw0_ball
  have hzQ : z ∈ Q := (mem_constrainedSublevelSet_iff.mp hzA).1
  have hw0Q : w ∈ Q := (mem_constrainedSublevelSet_iff.mp hw0A).1
  have hw0α : f w ≤ α := by
    exact WithTop.coe_le_coe.mp (mem_constrainedSublevelSet_iff.mp hw0A).2
  exact lowerBound_of_reflectedPoint (Q := Q) (f := f) (α := α) (x0 := (x0' : E))
    (z := z) (w := w) hf_convex hzQ hw0Q
    (lineMap_reflectedPoint_half (x0' : E) z) hw0α

omit [FiniteDimensional ℝ E] in
/-- A lower bound on the intersection of a constrained sublevel set with a closed ball gives
a global radius bound for the sublevel set by positive strong convexity. -/
private lemma norm_le_of_mem_constrainedSublevelSet_of_localLowerBound
    {Q : Set E} {f : E → ℝ} {μ α m r : ℝ} {x0 : E}
    (hf : StrongConvexOn Q μ f) (hμ : 0 < μ)
    (hr : 0 < r)
    (hx0A : x0 ∈ constrainedSublevelSet Q (((↑) : ℝ → WithTop ℝ) ∘ f) α)
    (hm : ∀ z : E,
      z ∈ constrainedSublevelSet Q (((↑) : ℝ → WithTop ℝ) ∘ f) α ∩ Metric.closedBall x0 r →
        m ≤ f z)
    {x : E}
    (hx : x ∈ constrainedSublevelSet Q (((↑) : ℝ → WithTop ℝ) ∘ f) α) :
    ‖x - x0‖ ≤ r + 2 * (α - m) / (μ * r) := by
  rcases mem_constrainedSublevelSet_iff.mp hx0A with ⟨hx0Q, hx0α_top⟩
  rcases mem_constrainedSublevelSet_iff.mp hx with ⟨hxQ, hxα_top⟩
  have hx0α : f x0 ≤ α := by
    exact WithTop.coe_le_coe.mp hx0α_top
  have hxα : f x ≤ α := by
    exact WithTop.coe_le_coe.mp hxα_top
  let B : ℝ := r + 2 * (α - m) / (μ * r)
  have hm_le_fx0 : m ≤ f x0 := by
    -- Apply the local lower bound to the base point itself.
    refine hm x0 ⟨hx0A, ?_⟩
    simp [Metric.mem_closedBall, hr.le]
  have hm_le_α : m ≤ α := le_trans hm_le_fx0 hx0α
  have hB_ge_r : r ≤ B := by
    -- The base-point estimate `m ≤ f x0 ≤ α` guarantees that the final enclosing radius already
    -- contains the local comparison ball.
    have hαm_nonneg : 0 ≤ α - m := sub_nonneg.mpr hm_le_α
    have hμr_nonneg : 0 ≤ μ * r := mul_nonneg hμ.le hr.le
    have hnonneg : 0 ≤ 2 * (α - m) / (μ * r) := by
      exact div_nonneg (mul_nonneg (by positivity) hαm_nonneg) hμr_nonneg
    dsimp [B]
    linarith
  by_cases hR_le : ‖x - x0‖ ≤ r
  · -- Points already inside the local comparison ball are automatically inside the final
    -- enclosing ball.
    exact hR_le.trans hB_ge_r
  · let R : ℝ := ‖x - x0‖
    have hR_def : R = ‖x - x0‖ := rfl
    have hR_gt : r < R := by
      dsimp [R]
      linarith
    have hR_pos : 0 < R := lt_trans hr hR_gt
    let t : ℝ := r / R
    let z : E := AffineMap.lineMap x0 x t
    have ht_pos : 0 < t := by
      dsimp [t]
      exact div_pos hr hR_pos
    have ht_nonneg : 0 ≤ t := ht_pos.le
    have ht_lt_one : t < 1 := by
      dsimp [t]
      exact (div_lt_one hR_pos).2 hR_gt
    have h1t_nonneg : 0 ≤ 1 - t := by
      linarith
    have hzQ : z ∈ Q := by
      -- The contracted point lies on the feasible segment from `x0` to `x`.
      simpa [z, AffineMap.lineMap_apply_module] using
        (hf.1 hx0Q hxQ h1t_nonneg ht_nonneg (by ring))
    have hzA :
        z ∈ constrainedSublevelSet Q (((↑) : ℝ → WithTop ℝ) ∘ f) α := by
      have hf_convex : ConvexOn ℝ Q f := by
        simpa using (strongConvexOn_zero.mp (hf.mono hμ.le))
      let A : Set E := {u ∈ Q | f u ≤ α}
      have hx0A' : x0 ∈ A := by
        simpa [A, mem_constrainedSublevelSet_iff] using hx0A
      have hxA' : x ∈ A := by
        simpa [A, mem_constrainedSublevelSet_iff] using hx
      have hzA' : z ∈ A := by
        simpa [z, A, AffineMap.lineMap_apply_module] using
          (hf_convex.convex_le α) hx0A' hxA' h1t_nonneg ht_nonneg (by ring)
      simpa [A, mem_constrainedSublevelSet_iff] using hzA'
    have hz_ball : z ∈ Metric.closedBall x0 r := by
      -- The contraction parameter `t = r / ‖x - x0‖` places `z` exactly on the sphere of radius
      -- `r` around `x0`.
      have hz_norm : ‖z - x0‖ = r := by
        calc
          ‖z - x0‖ = ‖t • (x - x0)‖ := by
            simp [z, AffineMap.lineMap_apply_module', sub_eq_add_neg]
          _ = |t| * ‖x - x0‖ := norm_smul t (x - x0)
          _ = t * R := by
            rw [abs_of_pos ht_pos, hR_def]
          _ = r := by
            dsimp [t]
            field_simp [hR_pos.ne']
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz_norm.le
    have hm_le_fz : m ≤ f z := hm z ⟨hzA, hz_ball⟩
    have hstrong := hf.2 hx0Q hxQ h1t_nonneg ht_nonneg (by ring)
    have hupper : f z ≤ α - (μ / 2) * (r * (R - r)) := by
      -- Express the quadratic penalty in terms of the comparison radius.
      have hfactor : (1 - t) * t * R ^ (2 : ℕ) = r * (R - r) := by
        dsimp [t]
        field_simp [hR_pos.ne']
      have hweighted : (1 - t) * f x0 + t * f x ≤ α := by
        have hleft : (1 - t) * f x0 ≤ (1 - t) * α :=
          mul_le_mul_of_nonneg_left hx0α h1t_nonneg
        have hright : t * f x ≤ t * α :=
          mul_le_mul_of_nonneg_left hxα ht_nonneg
        have hsum : (1 - t) * α + t * α = α := by
          ring
        linarith
      calc
        f z ≤ (1 - t) * f x0 + t * f x - (1 - t) * t * ((μ / 2) * ‖x0 - x‖ ^ (2 : ℕ)) := by
          simpa [z, AffineMap.lineMap_apply_module] using hstrong
        _ ≤ α - (1 - t) * t * ((μ / 2) * ‖x0 - x‖ ^ (2 : ℕ)) := by
          exact sub_le_sub_right hweighted _
        _ = α - (μ / 2) * (r * (R - r)) := by
          have hrewrite :
              (1 - t) * t * ((μ / 2) * R ^ (2 : ℕ)) = (μ / 2) * (r * (R - r)) := by
            rw [← hfactor]
            ring
          rw [norm_sub_rev, ← hR_def, hrewrite]
    have hbound' : μ * (r * (R - r)) ≤ 2 * (α - m) := by
      -- Compare the local lower bound with the contracted-point upper bound.
      nlinarith
    have hR_sub : R - r ≤ 2 * (α - m) / (μ * r) := by
      have hμr_pos : 0 < μ * r := mul_pos hμ hr
      have hmul : (R - r) * (μ * r) ≤ 2 * (α - m) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hbound'
      exact (le_div_iff₀ hμr_pos).2 hmul
    have hR_bound : R ≤ B := by
      dsimp [B]
      linarith
    simpa [B, hR_def] using hR_bound

/-- In a finite-dimensional real normed space, every constrained level set of a positive strongly
convex real-valued objective is bounded. -/
public theorem isBounded_constrainedSublevelSet
    {Q : Set E} {f : E → ℝ} {μ α : ℝ}
    (hf : StrongConvexOn Q μ f) (hμ : 0 < μ) :
    Bornology.IsBounded
      (constrainedSublevelSet Q (((↑) : ℝ → WithTop ℝ) ∘ f) α) := by
  classical
  let A : Set E := constrainedSublevelSet Q (((↑) : ℝ → WithTop ℝ) ∘ f) α
  by_cases hA_empty : A = ∅
  · -- The empty constrained sublevel set is bounded trivially.
    simp [A, hA_empty]
  · have hA_nonempty : A.Nonempty := Set.nonempty_iff_ne_empty.mpr hA_empty
    obtain ⟨x0, hx0A, r, hr, m, hm⟩ :=
      exists_localLowerBound_on_intrinsicClosedBall hf hμ
        (show A.Nonempty by simpa [A] using hA_nonempty)
    -- Use the local lower bound and the radial estimate to enclose the sublevel set.
    refine (Metric.isBounded_iff_subset_closedBall x0).2 ?_
    refine ⟨r + 2 * (α - m) / (μ * r), ?_⟩
    intro x hx
    have hnorm :
        ‖x - x0‖ ≤ r + 2 * (α - m) / (μ * r) :=
      norm_le_of_mem_constrainedSublevelSet_of_localLowerBound hf hμ hr hx0A hm
        (show x ∈ constrainedSublevelSet Q (((↑) : ℝ → WithTop ℝ) ∘ f) α by simpa [A] using hx)
    simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm

end StrongConvexOn

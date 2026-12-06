/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen, Wanli Ma, Suwan Wu, Yunxi Duan
-/

module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Infimum distance to a set

The distance to a fixed set is 1-Lipschitz in the point, and for a nonempty set
its square is the infimum of the squared distances. A one-step contraction of
the distance along a sequence gives a geometric bound and implies convergence
of the distances to zero when the contraction factor is less than one.

In a seminormed additive commutative group, the extended distance to a set is
the infimum of the extended norms of the differences. A scaled lower bound on
the extended distance can be checked on every point of the set. For two
nonempty sets, the infimum of the pairwise distances is positive exactly when
zero lies outside the closure of their pointwise difference.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces*, Chapters 1 and 5.
* R. Tyrrell Rockafellar, *Convex Analysis*, Section 11.
-/

public section

universe u

namespace Metric

/-- In a seminormed additive commutative group, the extended distance from `x` to `S`
is the infimum of `ENNReal.ofReal ‖y - x‖` over all `y ∈ S`. -/
theorem infEDist_eq_iInf_norm_sub {E : Type u} [SeminormedAddCommGroup E] (x : E) (S : Set E) :
    Metric.infEDist x S = (⨅ y ∈ S, ENNReal.ofReal ‖y - x‖) := by
  simp only [Metric.infEDist, edist_dist, dist_eq_norm_sub']

/-- In a pseudometric space, the absolute difference of the infimum distances from
two points to any fixed set is bounded by the distance between the points. This is
the pointwise form of the `1`-Lipschitz bound for the distance to a set. -/
theorem abs_infDist_sub_infDist_le_dist {α : Type u} [PseudoMetricSpace α] {C : Set α} (x y : α) :
    |Metric.infDist x C - Metric.infDist y C| ≤ dist x y := by
  simpa [Real.dist_eq, one_mul] using (Metric.lipschitz_infDist_pt C).dist_le_mul x y

open Filter
open scoped Topology

variable {X : Type u} [PseudoMetricSpace X]
variable {C : Set X} {xₙ : ℕ → X} {κ : ℝ}

/-- The squared infimum distance to a nonempty set is the infimum of the squared
distances to its points. -/
theorem infDist_sq_eq_iInf_dist_sq (x : X) (C : Set X) (hC : C.Nonempty) :
    Metric.infDist x C ^ 2 = ⨅ z : C, dist x z ^ 2 := by
  let distances : Set ℝ := Set.range (fun z : C ↦ dist x z ^ 2)
  change Metric.infDist x C ^ 2 = sInf distances
  have hdistances : distances.Nonempty := by
    obtain ⟨z, hz⟩ := hC
    exact ⟨_, ⟨⟨z, hz⟩, rfl⟩⟩
  have hbelow : BddBelow distances := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact sq_nonneg _
  apply le_antisymm
  · apply le_csInf hdistances
    rintro _ ⟨z, rfl⟩
    exact (sq_le_sq₀ Metric.infDist_nonneg dist_nonneg).mpr (Metric.infDist_le_dist_of_mem z.2)
  · have hinf : 0 ≤ sInf distances := le_csInf hdistances (by
      rintro _ ⟨z, rfl⟩
      exact sq_nonneg _)
    have hsqrt : Real.sqrt (sInf distances) ≤ Metric.infDist x C := by
      apply (Metric.le_infDist hC).mpr
      intro z hz
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) dist_nonneg).mp
      rw [Real.sq_sqrt hinf]
      exact csInf_le hbelow ⟨⟨z, hz⟩, rfl⟩
    calc
      sInf distances = Real.sqrt (sInf distances) ^ 2 := (Real.sq_sqrt hinf).symm
      _ ≤ Metric.infDist x C ^ 2 :=
        (sq_le_sq₀ (Real.sqrt_nonneg _) Metric.infDist_nonneg).mpr hsqrt

/-- If the infimum distances from a sequence to a fixed set contract at each step by a
nonnegative factor `κ`, the distance at index `n` is at most `κ ^ n` times the initial distance. -/
theorem infDist_le_geometric_of_contracts
    (hκ_nonneg : 0 ≤ κ)
    (hdist : ∀ n, Metric.infDist (xₙ (n + 1)) C ≤ κ * Metric.infDist (xₙ n) C) :
    ∀ n, Metric.infDist (xₙ n) C ≤ κ ^ n * Metric.infDist (xₙ 0) C := by
  intro n
  induction n with
  | zero =>
      -- At the initial index the geometric factor is `1`, so the claim is immediate.
      simp
  | succ n ihn =>
      -- Multiply the previous-step estimate by `κ` and use the contractive hypothesis.
      calc
        Metric.infDist (xₙ (n + 1)) C ≤ κ * Metric.infDist (xₙ n) C := hdist n
        _ ≤ κ * (κ ^ n * Metric.infDist (xₙ 0) C) :=
          mul_le_mul_of_nonneg_left ihn hκ_nonneg
        _ = κ ^ (n + 1) * Metric.infDist (xₙ 0) C := by
          rw [pow_succ', mul_assoc]

/-- If the infimum distances from a sequence to a fixed set contract at each step by a factor
`0 ≤ κ < 1`, these distances converge to zero. -/
theorem tendsto_infDist_zero_of_contracts
    (hκ_nonneg : 0 ≤ κ) (hκ_lt_one : κ < 1)
    (hdist : ∀ n, Metric.infDist (xₙ (n + 1)) C ≤ κ * Metric.infDist (xₙ n) C) :
    Tendsto (fun n ↦ Metric.infDist (xₙ n) C) atTop (𝓝 0) := by
  have hgeom := infDist_le_geometric_of_contracts hκ_nonneg hdist
  have hgeom_tendsto :
      Tendsto (fun n ↦ κ ^ n * Metric.infDist (xₙ 0) C) atTop (𝓝 0) := by
    -- The geometric majorant tends to `0` because `κ ^ n → 0`.
    simpa [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hκ_nonneg hκ_lt_one).mul_const
        (Metric.infDist (xₙ 0) C)
  -- Squeeze the nonnegative distance sequence between `0` and its geometric majorant.
  refine squeeze_zero (fun n ↦ Metric.infDist_nonneg) (fun n ↦ hgeom n) hgeom_tendsto

/-- For a positive real scale, the scaled extended distance from a point to a set is at
least one exactly when every scaled distance to a point of the set is at least one. -/
theorem one_le_ofReal_mul_infEDist_iff {X : Type*} [PseudoMetricSpace X] {x : X} {S : Set X}
    {a : ℝ} (ha : 0 < a) :
    (1 : ENNReal) ≤ ENNReal.ofReal a * Metric.infEDist x S ↔
      ∀ y ∈ S, 1 ≤ a * dist x y := by
  -- Divide by the positive scale so the infimum can be tested pointwise.
  have ha₀ := ENNReal.ofReal_ne_zero_iff.mpr ha
  have haTop : ENNReal.ofReal a ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl ha₀) (Or.inl haTop), Metric.le_infEDist]
  refine forall_congr' fun y ↦ forall_congr' fun _ ↦ ?_
  -- Return to real distances after undoing the division at each point.
  rw [ENNReal.div_le_iff_le_mul (Or.inl ha₀) (Or.inl haTop), edist_dist, mul_comm,
    ← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha.le dist_nonneg)

end Metric

open scoped Pointwise

/-- The distance-set between `C₁` and `C₂` is the image of `dist 0` on `C₁ - C₂`. -/
private lemma image2_norm_sub_eq_image_dist_sub {E : Type*} [SeminormedAddCommGroup E] (C₁ C₂ : Set E) :
    Set.image2 (fun x₁ x₂ : E => ‖x₁ - x₂‖) C₁ C₂ =
      (fun z : E => dist (0 : E) z) '' (C₁ - C₂) := by
  ext r
  constructor
  · rintro ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    refine ⟨x₁ - x₂, ?_, ?_⟩
    · exact ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    · simpa using (dist_zero_left (x₁ - x₂))
  · rintro ⟨z, hz, rfl⟩
    rcases hz with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    refine ⟨x₁, hx₁, x₂, hx₂, ?_⟩
    simpa using (dist_zero_left (x₁ - x₂)).symm

/-- Positivity of the infimum distance-set is equivalent to `0 ∉ closure (C₁ - C₂)`. -/
lemma sInf_norm_sub_pos_iff_zero_not_mem_closure_sub {E : Type*} [SeminormedAddCommGroup E]
    (C₁ C₂ : Set E) (hC₁ne : C₁.Nonempty) (hC₂ne : C₂.Nonempty) :
    0 < sInf (Set.image2 (fun x₁ x₂ : E => ‖x₁ - x₂‖) C₁ C₂) ↔
      (0 : E) ∉ closure (C₁ - C₂) := by
  classical
  have hsub_ne : (C₁ - C₂).Nonempty := by
    rcases hC₁ne with ⟨x₁, hx₁⟩
    rcases hC₂ne with ⟨x₂, hx₂⟩
    exact ⟨x₁ - x₂, x₁, hx₁, x₂, hx₂, rfl⟩
  -- Rewrite the `sInf` as an `infDist`.
  have hEq :
      sInf (Set.image2 (fun x₁ x₂ : E => ‖x₁ - x₂‖) C₁ C₂) =
        Metric.infDist (0 : E) (C₁ - C₂) := by
    have hglb :
        IsGLB ((fun z : E => dist (0 : E) z) '' (C₁ - C₂))
          (Metric.infDist (0 : E) (C₁ - C₂)) :=
      Metric.isGLB_infDist hsub_ne
    -- Use the greatest lower bound characterization of `sInf`.
    have :
        sInf ((fun z : E => dist (0 : E) z) '' (C₁ - C₂)) =
          Metric.infDist (0 : E) (C₁ - C₂) :=
      by
        have himage_ne :
            ((fun z : E => dist (0 : E) z) '' (C₁ - C₂)).Nonempty :=
          hsub_ne.image (fun z : E => dist (0 : E) z)
        exact hglb.csInf_eq himage_ne
    simpa [image2_norm_sub_eq_image_dist_sub C₁ C₂] using this
  -- Now apply the standard metric characterization of `closure`.
  -- `x ∉ closure s ↔ 0 < infDist x s`.
  simpa [hEq] using
    (Metric.infDist_pos_iff_notMem_closure (x := (0 : E)) (s := (C₁ - C₂)) hsub_ne).symm

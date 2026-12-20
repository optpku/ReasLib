/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen, Wanli Ma, Suwan Wu, Yunxi Duan
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Maps.Proper.Basic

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
    · simp
  · rintro ⟨z, hz, rfl⟩
    rcases hz with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    refine ⟨x₁, hx₁, x₂, hx₂, ?_⟩
    simp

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

open Filter Topology

/-- A lower hemicontinuous family of nonempty subsets of a proper space with
closed graph has jointly continuous distance. The fibers need not be compact
or convex. The lower bound only uses compactness of a closed ball. -/
theorem LowerHemicontinuousOn.continuousOn_infDist
    {T X : Type*} [TopologicalSpace T] [MetricSpace X] [ProperSpace X]
    {C : T → Set X} {s : Set T} (hC : LowerHemicontinuousOn C s)
    (hne : ∀ t ∈ s, (C t).Nonempty)
    (hg : IsClosed {p : T × X | p.1 ∈ s ∧ p.2 ∈ C p.1}) :
    ContinuousOn (fun p : T × X => Metric.infDist p.2 (C p.1)) (s ×ˢ Set.univ) := by
  rintro ⟨t,x⟩ ⟨ht, _⟩
  have hx : Tendsto (fun u => Metric.infDist x (C u)) (𝓝[s] t)
      (𝓝 (Metric.infDist x (C t))) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · obtain ⟨r, har, hr⟩ := exists_between ha
      let B := Metric.closedBall x r
      let : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall x r)
      let F : T × B → T × X := fun p => (p.1, p.2.val)
      have hcl := isClosedMap_fst_of_compactSpace _
        (hg.preimage (show Continuous F from continuous_fst.prodMk continuous_snd.subtype_val))
      have ht' : t ∈ (Prod.fst '' (F ⁻¹' {p : T × X | p.1 ∈ s ∧ p.2 ∈ C p.1}))ᶜ := by
        rintro ⟨⟨u,y⟩, ⟨_,hy⟩, rfl⟩
        exact hr.not_ge ((Metric.infDist_le_dist_of_mem hy).trans
          (by simpa [dist_comm] using (Metric.mem_closedBall.mp y.property)))
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (hcl.isOpen_compl.mem_nhds ht')] with u hu hout
      refine har.trans_le ((Metric.le_infDist (hne u hu)).2 fun y hy => ?_)
      by_contra! h
      exact hout ⟨(u, ⟨y, Metric.mem_closedBall.mpr (by simpa [dist_comm] using h.le)⟩),
        ⟨hu, hy⟩, rfl⟩
    · obtain ⟨y, hy, hxy⟩ := (Metric.infDist_lt_iff (hne t ht)).mp hb
      have hmeet : (C t ∩ Metric.ball x b).Nonempty :=
        ⟨y, hy, Metric.mem_ball.mpr (by rwa [dist_comm])⟩
      filter_upwards [lowerHemicontinuousWithinAt_iff.mp (hC t ht) _ Metric.isOpen_ball hmeet]
        with u hu
      obtain ⟨z, hz, hxz⟩ := hu
      exact (Metric.infDist_le_dist_of_mem hz).trans_lt (by rwa [dist_comm, ← Metric.mem_ball])
  have htend : Tendsto Prod.fst (𝓝[s ×ˢ (Set.univ : Set X)] (t,x)) (𝓝[s] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuousWithinAt_fst, eventually_mem_nhdsWithin.mono
      fun _ hp => hp.1⟩
  have hd : Tendsto (fun p : T × X => dist p.2 x) (𝓝[s ×ˢ Set.univ] (t,x)) (𝓝 0) := by
    simpa using (continuous_snd.dist (continuous_const (y := x))).continuousWithinAt
      (x := (t,x)) (s := s ×ˢ Set.univ) |>.tendsto
  have h := hx.comp htend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using h.sub hd)
    (by simpa only [add_zero] using h.add hd) ?_ ?_
  · intro p
    exact sub_le_iff_le_add.mpr (by rw [dist_comm]; exact Metric.infDist_le_infDist_add_dist)
  · intro p
    exact Metric.infDist_le_infDist_add_dist

/-- Pull the distance to a set back along a surjective isometry. -/
theorem Isometry.infDist_preimage_of_surjective {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f) (hs : Function.Surjective f)
    (x : X) (s : Set Y) : Metric.infDist x (f ⁻¹' s) = Metric.infDist (f x) s := by
  rw [← Metric.infDist_image hf, Set.image_preimage_eq _ hs]

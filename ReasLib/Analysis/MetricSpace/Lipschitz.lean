/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen, Xuanzhi Ren, Wanli Ma, Guangxuan Pan, Siyuan Shao, Chenyi Li
-/

module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.ThickenedIndicator
public import Mathlib.Topology.UnitInterval

/-!
# Lipschitz continuity on metric spaces

This module characterizes local Lipschitz continuity using positive-radius balls and
neighborhoods, both at a point and relative to a set. It proves closure properties
under composition and real scalar operations, and relates common Lipschitz bounds
for families to uniform equicontinuity.

It also proves that convex combinations of nonexpansive maps are nonexpansive and
constructs a Lipschitz cutoff that equals one on a set and vanishes at a prescribed
positive distance from it.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 3.
* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces*, Chapters 1 and 4.
* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 13.
* R. Tyrrell Rockafellar, *Convex Analysis*, Section 10.
* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear
  Programming*, Chapter 14.
-/

universe u v

open scoped Topology

variable {E : Type u} [NormedAddCommGroup E]

/-- A Lipschitz constant for the real-valued restriction of an extended-real-valued function
on a set bounds its absolute increment between any two points of that set. -/
public lemma abs_toReal_sub_le_mul_dist_of_lipschitzOnWith
    (f : E → EReal) {s : Set E} {L : NNReal}
    (hLip : LipschitzOnWith L (fun z ↦ (f z).toReal) s) {x y : E}
    (hx : x ∈ s) (hy : y ∈ s) :
    |(f y).toReal - (f x).toReal| ≤ (L : ℝ) * dist y x := by
  -- This is the metric reformulation of `LipschitzOnWith` for a real-valued codomain.
  simpa [Real.dist_eq] using hLip.dist_le_mul y hy x hx

/-! General metric-space characterizations of local Lipschitz continuity. -/

/-- A map is Lipschitz on a neighborhood of a point exactly when it is Lipschitz
on a positive-radius metric ball centered at that point. -/
public theorem locallyLipschitzNear_iff_exists_lipschitzOnWith_ball {X : Type u}
    {Y : Type v} [MetricSpace X] [MetricSpace Y] {T : X → Y} {x : X} :
    (∃ β : NNReal, ∃ s ∈ 𝓝 x, LipschitzOnWith β T s) ↔
      ∃ ρ > 0, ∃ β : NNReal, LipschitzOnWith β T (Metric.ball x ρ) := by
  constructor
  · rintro ⟨β, s, hs, hT⟩
    rcases Metric.mem_nhds_iff.mp hs with ⟨ρ, hρ, hball⟩
    exact ⟨ρ, hρ, β, hT.mono hball⟩
  · rintro ⟨ρ, hρ, β, hT⟩
    exact ⟨β, Metric.ball x ρ, Metric.ball_mem_nhds x hρ, hT⟩

/-- A map is locally Lipschitz on a set exactly when every point of the set has
a positive-radius ambient ball on which the map is Lipschitz. -/
public theorem locallyLipschitzOnSet_iff_forall_mem_exists_lipschitzOnWith_ball
    {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] {C : Set X} {T : X → Y} :
    (∀ x ∈ C, ∃ β : NNReal, ∃ s ∈ 𝓝 x, LipschitzOnWith β T s) ↔
      ∀ x ∈ C, ∃ ρ > 0, ∃ β : NNReal, LipschitzOnWith β T (Metric.ball x ρ) := by
  constructor
  · intro h x hx
    exact locallyLipschitzNear_iff_exists_lipschitzOnWith_ball.mp (h x hx)
  · intro h x hx
    exact locallyLipschitzNear_iff_exists_lipschitzOnWith_ball.mpr (h x hx)

/-- In metric spaces, local Lipschitz continuity is equivalent to having a
positive-radius ball around every point on which the map is Lipschitz. -/
public theorem locallyLipschitz_iff_forall_exists_lipschitzOnWith_ball {X : Type u}
    {Y : Type v} [MetricSpace X] [MetricSpace Y] {T : X → Y} :
    LocallyLipschitz T ↔
      ∀ x, ∃ ρ > 0, ∃ β : NNReal, LipschitzOnWith β T (Metric.ball x ρ) := by
  simp [LocallyLipschitz, locallyLipschitzNear_iff_exists_lipschitzOnWith_ball]

/-- A map between pseudometric spaces has a global Lipschitz bound exactly when it has a
strictly positive Lipschitz bound. Any bound `K` can be increased to `K + 1`. -/
public theorem exists_lipschitzWith_iff_exists_pos {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y} :
    (∃ K : NNReal, LipschitzWith K f) ↔
      ∃ K : NNReal, 0 < K ∧ LipschitzWith K f := by
  constructor
  · rintro ⟨K, hK⟩
    exact ⟨K + 1, by positivity, hK.weaken (le_add_of_nonneg_right zero_le_one)⟩
  · rintro ⟨K, -, hK⟩
    exact ⟨K, hK⟩

section

variable {X : Type u} {Z : Type v}
variable [PseudoEMetricSpace X] [PseudoEMetricSpace Z]

/-- `f` is locally Lipschitz at `x` within `Y` if it is Lipschitz on some
neighborhood of `x` relative to `Y`. -/
@[expose] public def LocallyLipschitzWithinAt (Y : Set X) (f : X → Z) (x : Y) : Prop :=
  ∃ K : NNReal, ∃ t ∈ nhdsWithin (x : X) Y, LipschitzOnWith K f t

/-- Unfolding formula for `LocallyLipschitzWithinAt`. -/
public theorem locallyLipschitzWithinAt_iff {Y : Set X} {f : X → Z} {x : Y} :
    LocallyLipschitzWithinAt Y f x ↔
      ∃ K : NNReal, ∃ t ∈ nhdsWithin (x : X) Y, LipschitzOnWith K f t :=
  Iff.rfl

/-- A locally Lipschitz map on `Y` is locally Lipschitz relative to `Y` at every point of `Y`. -/
public theorem LocallyLipschitzOn.locallyLipschitzWithinAt
    {Y : Set X} {f : X → Z} (h : LocallyLipschitzOn Y f) (x : Y) :
    LocallyLipschitzWithinAt Y f x :=
  h x.2

/-- A map is locally Lipschitz on `Y` exactly when it is locally Lipschitz relative to `Y`
at every point of `Y`. -/
public theorem locallyLipschitzOn_iff_forall_locallyLipschitzWithinAt
    {Y : Set X} {f : X → Z} :
    LocallyLipschitzOn Y f ↔ ∀ x : Y, LocallyLipschitzWithinAt Y f x := by
  constructor
  · intro h x
    exact h.locallyLipschitzWithinAt x
  · intro h x hx
    exact h ⟨x, hx⟩

end

open scoped BigOperators

/-- A finite pointwise convex combination of `1`-Lipschitz maps from a common
pseudometric space into a real normed space is `1`-Lipschitz. -/
public theorem LipschitzWith.convex_sum
    {I X F : Type*} [Fintype I] [PseudoMetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (β : I → ℝ) (R : I → X → F) (hR : ∀ i, LipschitzWith 1 (R i))
    (hβ : ∀ i, 0 ≤ β i) (hβ_sum : ∑ i, β i = 1) :
    LipschitzWith 1 (fun x : X ↦ ∑ i, β i • R i x) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  calc
    dist (∑ i, β i • R i x) (∑ i, β i • R i y)
        = ‖∑ i, β i • (R i x - R i y)‖ := by
          simp only [dist_eq_norm, smul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ i, ‖β i • (R i x - R i y)‖ := norm_sum_le _ _
    _ = ∑ i, β i * ‖R i x - R i y‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hβ i)]
    _ ≤ ∑ i, β i * dist x y := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi : ‖R i x - R i y‖ ≤ dist x y := by
            simpa [dist_eq_norm] using (hR i).dist_le_mul x y
          exact mul_le_mul_of_nonneg_left hi (hβ i)
    _ = (∑ i, β i) * dist x y := by rw [Finset.sum_mul]
    _ = (↑(1 : NNReal) : ℝ) * dist x y := by rw [hβ_sum, NNReal.coe_one]

/-- For every positive radius `ε`, the thickened indicator gives a real-valued
`ε⁻¹`-Lipschitz cutoff with values in `[0, 1]`. It equals one on `A` and vanishes
wherever the distance to `A` is at least `ε`. -/
public theorem Metric.exists_lipschitzWith_cutoff {E : Type u} [PseudoMetricSpace E]
    (A : Set E) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : E → ℝ,
      LipschitzWith ε.toNNReal⁻¹ ρ ∧
      Set.MapsTo ρ Set.univ unitInterval ∧
      (∀ ⦃x : E⦄, x ∈ A → ρ x = 1) ∧
      ∀ ⦃x : E⦄, ε ≤ Metric.infDist x A → ρ x = 0 := by
  let ρ : BoundedContinuousFunction E NNReal := thickenedIndicator hε A
  refine ⟨fun x ↦ (ρ x : ℝ), ?_, ?_, ?_, ?_⟩
  · change LipschitzWith ε.toNNReal⁻¹ (NNReal.toReal ∘ ⇑(thickenedIndicator hε A))
    simpa only [one_mul] using
      (NNReal.isometry_coe.lipschitzWith.comp (lipschitzWith_thickenedIndicator hε A))
  · intro x _
    constructor
    · exact_mod_cast (show (0 : NNReal) ≤ ρ x from bot_le)
    · exact_mod_cast (show ρ x ≤ (1 : NNReal) by simpa [ρ] using thickenedIndicator_le_one hε A x)
  · intro x hx
    have hρ : ρ x = (1 : NNReal) := by
      simpa [ρ] using thickenedIndicator_one hε A hx
    simpa using congrArg (fun r : NNReal ↦ (r : ℝ)) hρ
  · intro x hx
    have hx' : x ∉ Metric.thickening ε A := by
      rw [Metric.mem_thickening_iff]
      rintro ⟨z, hzA, hzx⟩
      exact not_lt_of_ge hx ((Metric.infDist_le_dist_of_mem hzA).trans_lt hzx)
    have hρ : ρ x = (0 : NNReal) := by
      simpa [ρ] using thickenedIndicator_zero hε A hx'
    simpa using congrArg (fun r : NNReal ↦ (r : ℝ)) hρ

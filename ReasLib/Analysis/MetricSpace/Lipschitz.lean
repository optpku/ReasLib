/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen, Xuanzhi Ren, Wanli Ma, Guangxuan Pan, Siyuan Shao, Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.ThickenedIndicator
public import Mathlib.Topology.MetricSpace.UniformConvergence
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

variable {X : Type u} {Y : Type v}
variable [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- `LocallyLipschitzAt F x` means that `F : X → Y` is Lipschitz on some
positive-radius closed ball centered at `x`. -/
public class LocallyLipschitzAt (F : X → Y) (x : X) : Prop where
  /-- A positive-radius closed ball on which `F` satisfies a Lipschitz condition. -/
  exists_lipschitzOnWith_closedBall :
    ∃ ε : ℝ, (0 : ℝ) < ε ∧ ∃ K : NNReal, LipschitzOnWith K F (Metric.closedBall x ε)

/-- A map is locally Lipschitz at a point exactly when it has a nonnegative Lipschitz
bound on some positive-radius closed ball centered at that point. -/
public theorem locallyLipschitzAt_iff {F : X → Y} {x : X} :
    LocallyLipschitzAt F x ↔
      ∃ ε : ℝ, (0 : ℝ) < ε ∧ ∃ K : NNReal, LipschitzOnWith K F (Metric.closedBall x ε) := by
  constructor
  · intro h
    exact h.exists_lipschitzOnWith_closedBall
  · rintro ⟨ε, hε, K, hK⟩
    exact ⟨ε, hε, K, hK⟩

/-- A fixed Lipschitz bound on a positive-radius closed ball centered at `x` gives
local Lipschitz continuity at `x`. -/
public theorem locallyLipschitzAt_of_closedBall
    {F : X → Y} {x : X} {K : NNReal}
    (h_lipschitz : ∃ ε : ℝ, (0 : ℝ) < ε ∧ LipschitzOnWith K F (Metric.closedBall x ε)) :
    LocallyLipschitzAt F x := by
  rcases h_lipschitz with ⟨ε, hε, hK⟩
  exact ⟨ε, hε, K, hK⟩

/-- A map with a global Lipschitz bound is locally Lipschitz at every point. -/
public theorem locallyLipschitzAt_of_lipschitzOnWith_univ
    (f : X → Y) (x : X) {K : NNReal} (h_lipschitz : LipschitzOnWith K f Set.univ) :
    LocallyLipschitzAt f x :=
  locallyLipschitzAt_of_closedBall ⟨1, zero_lt_one, h_lipschitz.mono (Set.subset_univ _)⟩

/-- Negating a real-valued function preserves local Lipschitz continuity at the same point,
with the same closed-ball radius and Lipschitz bound. -/
public theorem LocallyLipschitzAt.neg {f : X → ℝ} {x : X}
    (h_local : LocallyLipschitzAt f x) :
    LocallyLipschitzAt (fun y ↦ -f y) x := by
  rcases locallyLipschitzAt_iff.mp h_local with ⟨ε, hε, K, hK⟩
  refine locallyLipschitzAt_of_closedBall (K := K) ⟨ε, hε, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro a ha b hb
  simpa only [dist_neg_neg] using hK.dist_le_mul a ha b hb

/-- A map is locally Lipschitz at `x` exactly when it has a Lipschitz bound on some
neighborhood of `x`. -/
public theorem locallyLipschitzAt_iff_exists_lipschitzOnWith_nhds {F : X → Y} {x : X} :
    LocallyLipschitzAt F x ↔ ∃ K : NNReal, ∃ s ∈ 𝓝 x, LipschitzOnWith K F s := by
  constructor
  · intro h
    rcases locallyLipschitzAt_iff.mp h with ⟨ε, hε, K, hK⟩
    exact ⟨K, Metric.closedBall x ε, Metric.closedBall_mem_nhds x hε, hK⟩
  · rintro ⟨K, s, hs, hK⟩
    rcases Metric.mem_nhds_iff.mp hs with ⟨ε, hε, hball⟩
    exact locallyLipschitzAt_of_closedBall
      ⟨ε / 2, half_pos hε, hK.mono ((Metric.closedBall_subset_ball (half_lt_self hε)).trans hball)⟩

/-- A constant map is locally Lipschitz at every point, with Lipschitz bound zero. -/
public instance LocallyLipschitzAt.const (y : Y) (x : X) :
    LocallyLipschitzAt (fun _ : X => y) x :=
  locallyLipschitzAt_of_closedBall (K := 0)
    ⟨1, zero_lt_one, (LipschitzWith.const y).lipschitzOnWith⟩

/-- Real absolute value has Lipschitz bound one on a neighborhood of every real point. -/
public instance LocallyLipschitzAt.abs (x : ℝ) : LocallyLipschitzAt _root_.abs x :=
  locallyLipschitzAt_of_closedBall (K := 1)
    ⟨1, zero_lt_one, by
      rw [show (_root_.abs : ℝ → ℝ) = norm from funext fun r ↦ (Real.norm_eq_abs r).symm]
      exact (lipschitzWith_one_norm : LipschitzWith 1 (norm : ℝ → ℝ)).lipschitzOnWith⟩

/-- The sum of two scalar maps locally Lipschitz at a point is locally Lipschitz there. -/
public theorem LocallyLipschitzAt.add {f g : X → ℝ} {x : X}
    (hf : LocallyLipschitzAt f x) (hg : LocallyLipschitzAt g x) :
    LocallyLipschitzAt (fun y ↦ f y + g y) x := by
  rcases locallyLipschitzAt_iff.mp hf with ⟨εf, hεf, Kf, hKf⟩
  rcases locallyLipschitzAt_iff.mp hg with ⟨εg, hεg, Kg, hKg⟩
  let ε := min εf εg
  have hε : 0 < ε := lt_min hεf hεg
  refine locallyLipschitzAt_of_closedBall (K := Kf + Kg) ⟨ε, hε, ?_⟩
  have hf' : LipschitzOnWith Kf f (Metric.closedBall x ε) :=
    hKf.mono <| Metric.closedBall_subset_closedBall (min_le_left _ _)
  have hg' : LipschitzOnWith Kg g (Metric.closedBall x ε) :=
    hKg.mono <| Metric.closedBall_subset_closedBall (min_le_right _ _)
  -- Intersect the two closed-ball witnesses and add the resulting Lipschitz bounds.
  simpa [ε] using hf'.add hg'

/-- The difference of two scalar maps locally Lipschitz at a point is locally Lipschitz there. -/
public theorem LocallyLipschitzAt.sub {u v : X → ℝ} {x : X}
    (hu : LocallyLipschitzAt u x) (hv : LocallyLipschitzAt v x) :
    LocallyLipschitzAt (fun y ↦ u y - v y) x := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- A map locally Lipschitz at a point is continuous there. -/
public theorem LocallyLipschitzAt.continuousAt
    {F : X → Y} {x : X} (hF : LocallyLipschitzAt F x) :
    ContinuousAt F x := by
  obtain ⟨K, s, hs, hKs⟩ := locallyLipschitzAt_iff_exists_lipschitzOnWith_nhds.mp hF
  exact hKs.continuousOn.continuousAt hs

/-- Composing a map locally Lipschitz at `x` with a map locally Lipschitz at its value
preserves local Lipschitz continuity at `x`. -/
public theorem LocallyLipschitzAt.comp
    {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {f : X → Y} {g : Y → Z} {x : X}
    (hg : LocallyLipschitzAt g (f x)) (hf : LocallyLipschitzAt f x) :
    LocallyLipschitzAt (g ∘ f) x := by
  obtain ⟨Kf, s, hs, hfs⟩ := locallyLipschitzAt_iff_exists_lipschitzOnWith_nhds.mp hf
  obtain ⟨Kg, t, ht, hgt⟩ := locallyLipschitzAt_iff_exists_lipschitzOnWith_nhds.mp hg
  have hpre : f ⁻¹' t ∈ 𝓝 x := hf.continuousAt ht
  exact locallyLipschitzAt_iff_exists_lipschitzOnWith_nhds.mpr
    ⟨Kg * Kf, s ∩ f ⁻¹' t, Filter.inter_mem hs hpre,
      hgt.comp (hfs.mono Set.inter_subset_left) (fun _ hy ↦ hy.2)⟩

end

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

/-- A finite sum of functions indexed by a finite set `s` that are
Lipschitz near `x` is again Lipschitz near `x`. -/
public theorem locallyLipschitzAt_finsetSum
    {ι X : Type*} [PseudoMetricSpace X] (s : Finset ι) (f : ι → X → ℝ) (x : X)
    (h_local : ∀ i ∈ s, LocallyLipschitzAt (f i) x) :
    LocallyLipschitzAt (fun y ↦ s.sum fun i ↦ f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty] using (LocallyLipschitzAt.const (X := X) (0 : ℝ) x)
  | @insert i s hi hs =>
      have hi_local : LocallyLipschitzAt (f i) x := h_local i (by simp)
      have hs_local : ∀ j ∈ s, LocallyLipschitzAt (f j) x := by
        intro j hj
        exact h_local j (by simp [hj])
      -- Split off the head term and close the remaining finite sum by the induction hypothesis.
      simpa [Finset.sum_insert hi] using hi_local.add (hs hs_local)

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

/-- A function is Lipschitz on a set if a single nonnegative Lipschitz constant
bounds the extended distances between its values for every pair of points in the set. -/
@[expose] public def Function.LipschitzRelativeTo {α β : Type*}
    [PseudoEMetricSpace α] [PseudoEMetricSpace β] (f : α → β) (S : Set α) : Prop :=
  ∃ K : NNReal, LipschitzOnWith K f S

/-- A family is equi-Lipschitz on a set if one nonnegative Lipschitz constant works
for every member of the family and every pair of points in the set. -/
@[expose] public def Function.EquiLipschitzRelativeTo {ι α β : Type*}
    [PseudoEMetricSpace α] [PseudoEMetricSpace β] (f : ι → α → β) (S : Set α) : Prop :=
  ∃ K : NNReal, ∀ i : ι, LipschitzOnWith K (f i) S

/-- A family with a common Lipschitz constant on `S` is uniformly equicontinuous on `S`. -/
public theorem Function.EquiLipschitzRelativeTo.uniformEquicontinuousOn {ι α β : Type*}
    [PseudoEMetricSpace α] [PseudoEMetricSpace β] {f : ι → α → β} {S : Set α}
    (hf : Function.EquiLipschitzRelativeTo f S) : UniformEquicontinuousOn f S := by
  obtain ⟨K, hK⟩ := hf
  exact LipschitzOnWith.uniformEquicontinuousOn f K hK

/-- A function that is Lipschitz on a set is uniformly continuous on that set. -/
public theorem Function.LipschitzRelativeTo.uniformContinuousOn {α β : Type*}
    [PseudoEMetricSpace α] [PseudoEMetricSpace β] {f : α → β} {S : Set α}
    (hf : Function.LipschitzRelativeTo f S) : UniformContinuousOn f S := by
  rcases hf with ⟨K, hK⟩
  exact hK.uniformContinuousOn

/-- A Lipschitz function on a set remains Lipschitz when restricting to a subset. -/
public theorem Function.LipschitzRelativeTo.mono {α β : Type*}
    [PseudoEMetricSpace α] [PseudoEMetricSpace β] {f : α → β} {S T : Set α}
    (hT : Function.LipschitzRelativeTo f T) (hST : S ⊆ T) :
    Function.LipschitzRelativeTo f S := by
  rcases hT with ⟨K, hK⟩
  exact ⟨K, hK.mono hST⟩

section

variable {E : Type u} [PseudoMetricSpace E]

/-- The pointwise maximum of two scalar fields that are
locally Lipschitz at `x` is locally Lipschitz at `x`. -/
public theorem LocallyLipschitzAt.max_real {f g : E → ℝ} {x : E}
    (hf : LocallyLipschitzAt f x) (hg : LocallyLipschitzAt g x) :
    LocallyLipschitzAt (fun y ↦ Max.max (f y) (g y)) x := by
  rcases locallyLipschitzAt_iff.mp hf with ⟨εf, hεf, Kf, hKf⟩
  rcases locallyLipschitzAt_iff.mp hg with ⟨εg, hεg, Kg, hKg⟩
  refine locallyLipschitzAt_iff.mpr ?_
  refine ⟨min εf εg, lt_min hεf hεg, Max.max Kf Kg, ?_⟩
  -- Work on the smaller closed ball where both original Lipschitz bounds are available.
  refine LipschitzOnWith.of_dist_le_mul
    (s := Metric.closedBall x (min εf εg))
    (f := fun y ↦ Max.max (f y) (g y))
    (K := Max.max Kf Kg) fun y hy z hz ↦ ?_
  have hyf : y ∈ Metric.closedBall x εf :=
    Metric.closedBall_subset_closedBall (min_le_left _ _) hy
  have hzf : z ∈ Metric.closedBall x εf :=
    Metric.closedBall_subset_closedBall (min_le_left _ _) hz
  have hyg : y ∈ Metric.closedBall x εg :=
    Metric.closedBall_subset_closedBall (min_le_right _ _) hy
  have hzg : z ∈ Metric.closedBall x εg :=
    Metric.closedBall_subset_closedBall (min_le_right _ _) hz
  -- The real-valued maximum is 1-Lipschitz in its two scalar inputs.
  calc
    dist (Max.max (f y) (g y)) (Max.max (f z) (g z))
        = |Max.max (f y) (g y) - Max.max (f z) (g z)| := by
            rw [Real.dist_eq]
    _ ≤ Max.max |f y - f z| |g y - g z| := abs_max_sub_max_le_max _ _ _ _
    _ = Max.max (dist (f y) (f z)) (dist (g y) (g z)) := by
          rw [Real.dist_eq, Real.dist_eq]
    _ ≤ Max.max Kf Kg * dist y z := by
          refine max_le_iff.mpr ⟨?_, ?_⟩
          · exact (hKf.dist_le_mul y hyf z hzf).trans <|
              mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
          · exact (hKg.dist_le_mul y hyg z hzg).trans <|
              mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

/-- Composing a locally Lipschitz scalar field with the
absolute value preserves local Lipschitz continuity at `x`. -/
public theorem LocallyLipschitzAt.abs_real {f : E → ℝ} {x : E}
    (hf : LocallyLipschitzAt f x) :
    LocallyLipschitzAt (fun y ↦ |f y|) x := by
  rcases locallyLipschitzAt_iff.mp hf with ⟨ε, hε, K, hK⟩
  refine locallyLipschitzAt_iff.mpr ?_
  refine ⟨ε, hε, K, ?_⟩
  -- The scalar absolute value is globally 1-Lipschitz, so the closed-ball constant is unchanged.
  refine LipschitzOnWith.of_dist_le_mul
    (s := Metric.closedBall x ε)
    (f := fun y ↦ |f y|)
    (K := K) fun y hy z hz ↦ ?_
  calc
    dist |f y| |f z| = |(|f y| - |f z|)| := by rw [Real.dist_eq]
    _ ≤ |f y - f z| := abs_abs_sub_abs_le_abs_sub _ _
    _ = dist (f y) (f z) := by rw [Real.dist_eq]
    _ ≤ K * dist y z := hK.dist_le_mul y hy z hz

/-- The sum of two locally Lipschitz scalar fields is locally
Lipschitz at `x`. -/
public theorem LocallyLipschitzAt.add_real {f g : E → ℝ} {x : E}
    (hf : LocallyLipschitzAt f x) (hg : LocallyLipschitzAt g x) :
    LocallyLipschitzAt (fun y ↦ f y + g y) x := by
  rcases locallyLipschitzAt_iff.mp hf with ⟨εf, hεf, Kf, hKf⟩
  rcases locallyLipschitzAt_iff.mp hg with ⟨εg, hεg, Kg, hKg⟩
  refine locallyLipschitzAt_iff.mpr ?_
  refine ⟨min εf εg, lt_min hεf hεg, Kf + Kg, ?_⟩
  -- Intersect the two closed-ball witnesses and add the branchwise distance estimates.
  refine LipschitzOnWith.of_dist_le_mul
    (s := Metric.closedBall x (min εf εg))
    (f := fun y ↦ f y + g y)
    (K := Kf + Kg) fun y hy z hz ↦ ?_
  have hyf : y ∈ Metric.closedBall x εf :=
    Metric.closedBall_subset_closedBall (min_le_left _ _) hy
  have hzf : z ∈ Metric.closedBall x εf :=
    Metric.closedBall_subset_closedBall (min_le_left _ _) hz
  have hyg : y ∈ Metric.closedBall x εg :=
    Metric.closedBall_subset_closedBall (min_le_right _ _) hy
  have hzg : z ∈ Metric.closedBall x εg :=
    Metric.closedBall_subset_closedBall (min_le_right _ _) hz
  calc
    dist (f y + g y) (f z + g z)
        ≤ dist (f y) (f z) + dist (g y) (g z) := by
            simpa [dist_eq_norm, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
              dist_add_add_le (f y) (g y) (f z) (g z)
    _ ≤ Kf * dist y z + Kg * dist y z := add_le_add
          (hKf.dist_le_mul y hyf z hzf) (hKg.dist_le_mul y hyg z hzg)
    _ = (Kf + Kg) * dist y z := by ring

/-- A finite sum of locally Lipschitz scalar fields is
locally Lipschitz at `x`. -/
public theorem LocallyLipschitzAt.finsetSum_real
    {ι : Type*}
    (s : Finset ι)
    (f : ι → E → ℝ)
    (x : E)
    (h_local : ∀ i ∈ s, LocallyLipschitzAt (f i) x) :
    LocallyLipschitzAt (fun y ↦ Finset.sum s (fun i ↦ f i y)) x := by
  -- Build the finite sum by repeatedly adding one locally Lipschitz summand at a time.
  induction s using Finset.cons_induction_on with
  | empty =>
      simpa using (LocallyLipschitzAt.const (0 : ℝ) x)
  | cons i t hi ih =>
      have hi_local : LocallyLipschitzAt (f i) x :=
        h_local i (by simp)
      have ht_local : LocallyLipschitzAt (fun y ↦ Finset.sum t (fun j ↦ f j y)) x :=
        ih (fun j hj ↦ h_local j (by simp [hj]))
      -- The `Finset.cons` formula rewrites the larger finite sum as one new summand plus the tail.
      simpa [Finset.sum_cons, hi] using
        LocallyLipschitzAt.add_real hi_local ht_local

end

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Local and global Hölder continuity

This module defines Hölder continuity on a set and within a set at a point
using pairwise Hölder bounds with an exponent in `(0, 1]`. It also defines
a pointwise estimate relative to the center of a ball and local pairwise
Hölder continuity with a fixed exponent.

Local Hölder continuity with positive exponent implies continuity. On a
compact metric domain, a Lebesgue number gives a uniform Hölder estimate for
nearby pairs, and the diameter of the image extends it to all pairs.
-/

@[expose] public section

open scoped Topology NNReal ENNReal

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- A map `F` is Hölder continuous on `D` if it is `(γ, p)`-Hölder on `D` for some
nonnegative constant `γ` and exponent `p ∈ (0, 1]`. -/
def HolderContinuousOn (D : Set X) (F : X → Y) : Prop :=
  ∃ γ : ℝ≥0, ∃ p : ℝ≥0, p ∈ Set.Ioc (0 : ℝ≥0) 1 ∧ HolderOnWith γ p F D

/-- Hölder continuity on a set is classically decidable. -/
noncomputable instance instDecidableHolderContinuousOn (D : Set X) (F : X → Y) :
    Decidable (HolderContinuousOn D F) :=
  Classical.propDecidable _

/-- Hölder continuity on a set is equivalent to a Hölder bound there with some
nonnegative constant and exponent in `(0, 1]`. -/
theorem holderContinuousOn_iff {D : Set X} {F : X → Y} :
    HolderContinuousOn D F ↔
      ∃ γ : ℝ≥0, ∃ p : ℝ≥0, p ∈ Set.Ioc (0 : ℝ≥0) 1 ∧ HolderOnWith γ p F D :=
  Iff.rfl

/-- A Hölder continuous map on `D` admits a nonnegative Hölder constant and an exponent in
`(0, 1]` that work on all of `D`. -/
theorem HolderContinuousOn.exists_holderOnWith {D : Set X} {F : X → Y}
    (hF : HolderContinuousOn D F) :
    ∃ γ : ℝ≥0, ∃ p : ℝ≥0, p ∈ Set.Ioc (0 : ℝ≥0) 1 ∧ HolderOnWith γ p F D :=
  holderContinuousOn_iff.mp hF

/-- A Lipschitz map on `D` is Hölder continuous on `D` with exponent `1`. -/
theorem LipschitzOnWith.holderContinuousOn {D : Set X} {F : X → Y} {γ : ℝ≥0}
    (hF : LipschitzOnWith γ F D) :
    HolderContinuousOn D F := by
  refine holderContinuousOn_iff.mpr ⟨γ, 1, ?_, hF.holderOnWith⟩
  simp [Set.mem_Ioc]

/-- Hölder continuity on `D` implies continuity on `D`. -/
theorem HolderContinuousOn.continuousOn {D : Set X} {F : X → Y} (hF : HolderContinuousOn D F) :
    ContinuousOn F D := by
  rcases hF.exists_holderOnWith with ⟨γ, p, hp, hholder⟩
  exact hholder.continuousOn hp.1

/-- A map `F` is Hölder continuous within `D` at `x` if `x ∈ D` and `F` is
`(γ, p)`-Hölder on a neighborhood of `x` within `D` for some nonnegative constant `γ`
and exponent `p ∈ (0, 1]`. -/
def HolderContinuousWithinAt (D : Set X) (F : X → Y) (x : X) : Prop :=
  x ∈ D ∧
    ∃ γ : ℝ≥0, ∃ p : ℝ≥0, p ∈ Set.Ioc (0 : ℝ≥0) 1 ∧
      ∃ s : Set X, s ∈ 𝓝[D] x ∧ HolderOnWith γ p F s

/-- Hölder continuity within a set at a point is classically decidable. -/
noncomputable instance instDecidableHolderContinuousWithinAt
    (D : Set X) (F : X → Y) (x : X) :
    Decidable (HolderContinuousWithinAt D F x) :=
  Classical.propDecidable _

/-- Hölder continuity within `D` at `x` is equivalent to membership in `D` and
a Hölder bound with exponent in `(0, 1]` on some neighborhood of `x` within `D`. -/
theorem holderContinuousWithinAt_iff {D : Set X} {F : X → Y} {x : X} :
    HolderContinuousWithinAt D F x ↔
      x ∈ D ∧
        ∃ γ : ℝ≥0, ∃ p : ℝ≥0, p ∈ Set.Ioc (0 : ℝ≥0) 1 ∧
          ∃ s : Set X, s ∈ 𝓝[D] x ∧ HolderOnWith γ p F s :=
  Iff.rfl

/-- Hölder continuity within `D` at `x` implies that `x` belongs to `D`. -/
theorem HolderContinuousWithinAt.mem {D : Set X} {F : X → Y} {x : X}
    (hF : HolderContinuousWithinAt D F x) : x ∈ D :=
  (holderContinuousWithinAt_iff.mp hF).1

/-- Hölder continuity within `D` at `x` supplies a neighborhood within `D` on which a
single nonnegative Hölder constant and exponent in `(0, 1]` work. -/
theorem HolderContinuousWithinAt.exists_holderOnWith {D : Set X} {F : X → Y} {x : X}
    (hF : HolderContinuousWithinAt D F x) :
    ∃ γ : ℝ≥0, ∃ p : ℝ≥0, p ∈ Set.Ioc (0 : ℝ≥0) 1 ∧
      ∃ s : Set X, s ∈ 𝓝[D] x ∧ HolderOnWith γ p F s :=
  (holderContinuousWithinAt_iff.mp hF).2

/-- Hölder continuity within `D` at `x` implies continuity within `D` at `x`. -/
theorem HolderContinuousWithinAt.continuousWithinAt
    {D : Set X} {F : X → Y} {x : X} (hF : HolderContinuousWithinAt D F x) :
    ContinuousWithinAt F D x := by
  rcases hF.exists_holderOnWith with ⟨γ, p, hp, s, hs, hholder⟩
  have hxs : x ∈ s := mem_of_mem_nhdsWithin hF.mem hs
  exact ((hholder.continuousOn hp.1) x hxs).mono_of_mem_nhdsWithin hs

/-- A Hölder continuous map on `D` is Hölder continuous within `D` at each point of `D`. -/
theorem HolderContinuousOn.holderContinuousWithinAt
    {D : Set X} {F : X → Y} {x : X} (hF : HolderContinuousOn D F) (hx : x ∈ D) :
    HolderContinuousWithinAt D F x := by
  rcases hF.exists_holderOnWith with ⟨γ, p, hp, hholder⟩
  exact holderContinuousWithinAt_iff.mpr ⟨hx, γ, p, hp, D, self_mem_nhdsWithin, hholder⟩

section HolderAt

variable {E : Type*} {F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
variable {γ : Set.Ioc (0 : ℝ≥0) 1} {f : E → F} {x : E}

/-- A map is Hölder continuous of order `γ ∈ (0, 1]` at `x` if a finite constant bounds
`dist (f x) (f y)` by `C * dist x y ^ γ` for every `y` in some positive-radius ball about `x`. -/
def HolderContinuousAt (γ : Set.Ioc (0 : ℝ≥0) 1) (f : E → F) (x : E) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0, ∀ y : E, dist y x < ε →
    dist (f x) (f y) ≤ C * dist x y ^ (γ : ℝ)

/-- A Hölder-continuous map at a point admits a positive-radius neighborhood and a finite Hölder
constant controlling the oscillation from the center point. -/
theorem HolderContinuousAt.exists_dist_le_mul_rpow (hf : HolderContinuousAt γ f x) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0, ∀ y : E, dist y x < ε →
      dist (f x) (f y) ≤ C * dist x y ^ (γ : ℝ) :=
  hf

end HolderAt

section LocalHolder

variable {E : Type*} {F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]

/-- A map is locally Hölder of exponent `r` if every point has a neighborhood on which it is
Hölder with exponent `r` and some local Hölder constant. -/
def LocallyHolderWith (r : ℝ≥0) (f : E → F) : Prop :=
  ∀ x : E, ∃ s : Set E, s ∈ 𝓝 x ∧ ∃ C : ℝ≥0, HolderOnWith C r f s

/-- A globally Hölder map is locally Hölder with the same exponent. -/
theorem HolderWith.locallyHolderWith
    {C r : ℝ≥0} {f : E → F} (hf : HolderWith C r f) :
    LocallyHolderWith r f := by
  intro x
  refine ⟨Set.univ, Filter.univ_mem, C, ?_⟩
  simpa using hf.holderOnWith Set.univ

end LocalHolder

section MetricLocalHolder

variable {E : Type*} {F : Type*} [MetricSpace E] [PseudoMetricSpace F]

/-- A Hölder estimate on a neighborhood of `x` holds with the same constant on some
positive-radius ball around `x`. -/
lemma HolderOnWith.exists_ball_of_mem_nhds {r : ℝ≥0} {f : E → F} {x : E} {s : Set E}
    {C : ℝ≥0} (hs : s ∈ 𝓝 x) (hC : HolderOnWith C r f s) :
    ∃ ε : ℝ, 0 < ε ∧ HolderOnWith C r f (Metric.ball x ε) := by
  rcases Metric.mem_nhds_iff.1 hs with ⟨ε, hεpos, hεsubset⟩
  exact ⟨ε, hεpos, hC.mono hεsubset⟩

/-- In a metric space, a locally Hölder map admits a Hölder estimate on some open
ball around each point. -/
theorem LocallyHolderWith.exists_holderOnWith_ball {r : ℝ≥0} {f : E → F}
    (hf : LocallyHolderWith r f) (x : E) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0, HolderOnWith C r f (Metric.ball x ε) := by
  rcases hf x with ⟨s, hs, C, hC⟩
  rcases HolderOnWith.exists_ball_of_mem_nhds hs hC with ⟨ε, hεpos, hball⟩
  exact ⟨ε, hεpos, C, hball⟩

end MetricLocalHolder


/-- A locally Hölder function on a real subtype is locally Hölder at each strictly smaller
exponent in `(0, 1]`, with possibly different local constants. -/
theorem LocallyHolderWith.of_lt
    {I : Set ℝ} {f : I → ℝ} {γ γ' : Set.Ioc (0 : ℝ≥0) 1}
    (hf : LocallyHolderWith γ f)
    (hγ'γ : (γ' : ℝ≥0) < γ) :
    LocallyHolderWith γ' f := by
  intro x
  -- Proof comment: extract a local `γ`-Hölder ball and shrink it to radius at most `1`,
  -- so the monotonicity lemma for Hölder exponents on bounded sets applies directly.
  rcases hf.exists_holderOnWith_ball x with ⟨ε, hε, C, hC⟩
  let δ : ℝ := min ε 1
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min hε zero_lt_one
  have hsubset : Metric.ball x δ ⊆ Metric.ball x ε := by
    intro y hy
    exact Metric.mem_ball.2 <| (Metric.mem_ball.1 hy).trans_le (min_le_left _ _)
  have hbounded : Bornology.IsBounded (Metric.ball x δ) := Metric.isBounded_ball
  rcases HolderOnWith.exists_holderOnWith_of_le
      (f := f) (r := (γ : ℝ≥0)) (s := (γ' : ℝ≥0)) (A := Metric.ball x δ)
      ⟨C, hC.mono hsubset⟩ (le_of_lt hγ'γ) hbounded with
    ⟨C', hC'⟩
  refine ⟨Metric.ball x δ, Metric.ball_mem_nhds _ hδ, C', hC'⟩

/-- A locally Hölder map of exponent in `(0, 1]` from a metric space to a pseudometric
space is continuous. -/
lemma continuous_of_locallyHolderWith
    {X : Type*} {Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]
    {γ : Set.Ioc (0 : ℝ≥0) 1} {f : X → Y}
    (hf : LocallyHolderWith γ f) :
    Continuous f := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  rcases hf x with ⟨s, hs, C, hC⟩
  -- Proof comment: a local Hölder witness is continuous on its witness set, hence continuous at
  -- the center point because the witness set is a neighborhood of that point.
  have hx : x ∈ s := mem_of_mem_nhds hs
  exact (hC.continuousOn γ.2.1 x hx).continuousAt hs

/-- On a nonempty compact metric space, a locally Hölder map of exponent in `(0, 1]` into a
pseudometric space admits one positive radius and one Hölder constant for all pairs closer
than that radius. -/
theorem LocallyHolderWith.exists_uniform_dist_bound
    {X : Type*} {Y : Type*} [MetricSpace X] [PseudoMetricSpace Y] [CompactSpace X] [Nonempty X]
    {γ : Set.Ioc (0 : ℝ≥0) 1} {f : X → Y}
    (hf : LocallyHolderWith γ f) :
    ∃ δ > 0, ∃ C : ℝ≥0, ∀ x y, dist x y < δ →
      dist (f x) (f y) ≤ C * dist x y ^ (γ : ℝ) := by
  classical
  choose ε hε C hC using fun x => hf.exists_holderOnWith_ball x
  let U : X → Set X := fun x => Metric.ball x (ε x / 2)
  have hcover : (Set.univ : Set X) ⊆ ⋃ x, U x := by
    intro x _
    refine Set.mem_iUnion.2 ⟨x, ?_⟩
    exact Metric.mem_ball_self (half_pos (hε x))
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hcover
  have hcover' : (Set.univ : Set X) ⊆ ⋃ i : {x // x ∈ t}, U i.1 := by
    intro x hx
    rcases Set.mem_iUnion.1 (ht hx) with ⟨i, hxi⟩
    rcases Set.mem_iUnion.1 hxi with ⟨hi, hxU⟩
    exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, hxU⟩
  obtain ⟨δ, hδpos, hδ⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun _ => Metric.isOpen_ball) hcover'
  let C₀ : ℝ≥0 := t.sup C
  refine ⟨δ, hδpos, C₀, ?_⟩
  intro x y hxy
  -- Proof comment: the Lebesgue radius places both points in one of the finitely many witness
  -- balls, and the finite supremum of their Hölder constants gives a uniform bound.
  have hxδ : x ∈ Metric.ball x δ := Metric.mem_ball_self hδpos
  rcases hδ x (by simp) with ⟨i, hi⟩
  have hxU : x ∈ U i.1 := hi hxδ
  have hyU : y ∈ U i.1 := hi (Metric.mem_ball.2 (by rwa [dist_comm]))
  have hhalf_le : ε i.1 / 2 ≤ ε i.1 := by
    nlinarith [hε i.1]
  have hxBall : x ∈ Metric.ball i.1 (ε i.1) := by
    exact Metric.mem_ball.2 <| (Metric.mem_ball.1 hxU).trans_le hhalf_le
  have hyBall : y ∈ Metric.ball i.1 (ε i.1) := by
    exact Metric.mem_ball.2 <| (Metric.mem_ball.1 hyU).trans_le hhalf_le
  have hlocal : dist (f x) (f y) ≤ C i.1 * dist x y ^ (γ : ℝ) :=
    (hC i.1).dist_le hxBall hyBall
  have hCi : C i.1 ≤ C₀ := Finset.le_sup i.2
  calc
    dist (f x) (f y) ≤ C i.1 * dist x y ^ (γ : ℝ) := hlocal
    _ ≤ C₀ * dist x y ^ (γ : ℝ) := by gcongr

/-- A locally Hölder real-valued function on a compact subset of the real line is globally
Hölder with the same exponent in `(0, 1]`. -/
theorem LocallyHolderWith.exists_holderWith_of_isCompact
    {I : Set ℝ} {f : I → ℝ} {γ : Set.Ioc (0 : ℝ≥0) 1}
    (hI : IsCompact I)
    (hf : LocallyHolderWith γ f) :
    ∃ C : ℝ≥0, HolderWith C γ f := by
  classical
  by_cases h_nonempty : Nonempty I
  · have hcompact : CompactSpace I := isCompact_iff_compactSpace.mp hI
    have hcont : Continuous f := continuous_of_locallyHolderWith hf
    obtain ⟨δ, hδpos, Cnear, hnear⟩ :=
      @LocallyHolderWith.exists_uniform_dist_bound I ℝ _ _ hcompact h_nonempty γ f hf
    let D : ℝ := Metric.diam (Set.range f)
    have hDnonneg : 0 ≤ D := Metric.diam_nonneg
    have hbounded := (@isCompact_range I ℝ _ _ hcompact f hcont).isBounded
    have hdiam : ∀ x y : I, dist (f x) (f y) ≤ D := by
      intro x y
      exact Metric.dist_le_diam_of_mem hbounded ⟨x, rfl⟩ ⟨y, rfl⟩
    let Cfar : ℝ≥0 := ⟨D / δ ^ (γ : ℝ), by positivity⟩
    let C : ℝ≥0 := max Cnear Cfar
    refine ⟨C, fun x y => ?_⟩
    -- Near pairs use the uniform radius. Far pairs use the diameter of the compact image.
    have hreal : dist (f x) (f y) ≤ (C : ℝ) * dist x y ^ (γ : ℝ) := by
      by_cases hxy : dist x y < δ
      · exact (hnear x y hxy).trans <| by
          gcongr
          exact le_max_left Cnear Cfar
      · have hδpow_pos : 0 < δ ^ (γ : ℝ) := Real.rpow_pos_of_pos hδpos _
        have hpow : δ ^ (γ : ℝ) ≤ dist x y ^ (γ : ℝ) :=
          Real.rpow_le_rpow hδpos.le (le_of_not_gt hxy) γ.2.1.le
        calc
          dist (f x) (f y) ≤ D := hdiam x y
          _ = (D / δ ^ (γ : ℝ)) * δ ^ (γ : ℝ) :=
            (div_mul_cancel₀ D hδpow_pos.ne').symm
          _ ≤ (D / δ ^ (γ : ℝ)) * dist x y ^ (γ : ℝ) :=
            mul_le_mul_of_nonneg_left hpow Cfar.coe_nonneg
          _ = (Cfar : ℝ) * dist x y ^ (γ : ℝ) := rfl
          _ ≤ (C : ℝ) * dist x y ^ (γ : ℝ) := by
            gcongr
            exact le_max_right Cnear Cfar
    have hdistPow : ENNReal.ofReal (dist x y ^ (γ : ℝ)) =
        ENNReal.ofReal (dist x y) ^ (γ : ℝ) :=
      (ENNReal.ofReal_rpow_of_nonneg dist_nonneg γ.2.1.le).symm
    calc
      edist (f x) (f y) = ENNReal.ofReal (dist (f x) (f y)) := edist_dist _ _
      _ ≤ ENNReal.ofReal ((C : ℝ) * dist x y ^ (γ : ℝ)) := ENNReal.ofReal_le_ofReal hreal
      _ = (C : ENNReal) * edist x y ^ (γ : ℝ) := by
        rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, edist_dist, hdistPow]
  · exact ⟨0, fun x _ => (h_nonempty ⟨x⟩).elim⟩

/-- A locally Hölder map of positive exponent from a metric space to a pseudometric space
is continuous. -/
theorem LocallyHolderWith.continuous
    {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]
    {q : ℝ≥0} {f : X → Y}
    (hq : 0 < q)
    (hf : LocallyHolderWith q f) :
    Continuous f := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  rcases hf x with ⟨s, hs, C, hC⟩
  -- Proof comment: a local Hölder witness is continuous on its neighborhood, so continuity at the
  -- center follows immediately.
  have hx : x ∈ s := mem_of_mem_nhds hs
  exact (hC.continuousOn hq x hx).continuousAt hs

/-- On a compact metric space, local Hölder control can be made
uniform on sufficiently small distances. -/
private lemma exists_uniformLocalHolderBound_of_compactMetric
    {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y] [CompactSpace X]
    {q : ℝ≥0} {f : X → Y}
    (hf : LocallyHolderWith q f) :
    ∃ δ > 0, ∃ C : ℝ≥0, ∀ x y, dist x y < δ →
      dist (f x) (f y) ≤ C * dist x y ^ (q : ℝ) := by
  classical
  choose ε hε C hC using fun x => hf.exists_holderOnWith_ball x
  let U : X → Set X := fun x ↦ Metric.ball x (ε x / 2)
  have hcover : (Set.univ : Set X) ⊆ ⋃ x, U x := by
    intro x _
    refine Set.mem_iUnion.2 ⟨x, ?_⟩
    exact Metric.mem_ball_self (half_pos (hε x))
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hcover
  have hcover' : (Set.univ : Set X) ⊆ ⋃ i : {x // x ∈ t}, U i.1 := by
    intro x hx
    rcases Set.mem_iUnion.1 (ht hx) with ⟨i, hxi⟩
    rcases Set.mem_iUnion.1 hxi with ⟨hi, hxU⟩
    exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, hxU⟩
  obtain ⟨δ, hδpos, hδ⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun _ => Metric.isOpen_ball) hcover'
  let C₀ : ℝ≥0 := t.sup C
  refine ⟨δ, hδpos, C₀, ?_⟩
  intro x y hxy
  -- Proof comment: the Lebesgue radius places both points in a single local witness ball, and the
  -- finite supremum of the witness constants gives a uniform estimate.
  have hxδ : x ∈ Metric.ball x δ := Metric.mem_ball_self hδpos
  rcases hδ x (by simp) with ⟨i, hi⟩
  have hxU : x ∈ U i.1 := hi hxδ
  have hyU : y ∈ U i.1 := hi <| by
    simpa [dist_comm] using Metric.mem_ball.2 hxy
  have hhalf_le : ε i.1 / 2 ≤ ε i.1 := by
    nlinarith [hε i.1]
  have hxBall : x ∈ Metric.ball i.1 (ε i.1) := by
    exact Metric.mem_ball.2 <| (Metric.mem_ball.1 hxU).trans_le hhalf_le
  have hyBall : y ∈ Metric.ball i.1 (ε i.1) := by
    exact Metric.mem_ball.2 <| (Metric.mem_ball.1 hyU).trans_le hhalf_le
  have hlocal : dist (f x) (f y) ≤ C i.1 * dist x y ^ (q : ℝ) :=
    (hC i.1).dist_le hxBall hyBall
  have hCi : C i.1 ≤ C₀ := Finset.le_sup i.2
  calc
    dist (f x) (f y) ≤ C i.1 * dist x y ^ (q : ℝ) := hlocal
    _ ≤ C₀ * dist x y ^ (q : ℝ) := by
          gcongr

/-- On a compact metric space, positive local Hölder control upgrades
to a global Hölder estimate. -/
theorem LocallyHolderWith.exists_holderWith_of_compactSpace
    {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]
    {q : ℝ≥0} {f : X → Y}
    (hq : 0 < q)
    [hcompact : CompactSpace X] (hf : LocallyHolderWith q f) :
    ∃ C : ℝ≥0, HolderWith C q f := by
  classical
  have hcont : Continuous f := hf.continuous hq
  obtain ⟨δ, hδpos, Cnear, hnear⟩ := exists_uniformLocalHolderBound_of_compactMetric hf
  let D : ℝ := Metric.diam (Set.range f)
  have hdiam : ∀ x y : X, dist (f x) (f y) ≤ D := by
    intro x y
    exact Metric.dist_le_diam_of_mem (isCompact_range hcont).isBounded ⟨x, rfl⟩ ⟨y, rfl⟩
  let Cfar : ℝ≥0 := ⟨D / δ ^ (q : ℝ), by positivity⟩
  refine ⟨max Cnear Cfar, ?_⟩
  intro x y
  -- Proof comment: nearby points use the uniform compactness estimate, while far points are
  -- controlled by the diameter of the compact image.
  by_cases hxy : dist x y < δ
  · have hlocal : dist (f x) (f y) ≤ max Cnear Cfar * dist x y ^ (q : ℝ) := by
      exact (hnear x y hxy).trans <| by
        gcongr
        exact le_max_left _ _
    have hlocal' :
        ENNReal.ofReal (dist (f x) (f y)) ≤
          ENNReal.ofReal (max Cnear Cfar * dist x y ^ (q : ℝ)) :=
      ENNReal.ofReal_le_ofReal hlocal
    simpa [edist_dist, ENNReal.ofReal_mul, ENNReal.ofReal_rpow_of_nonneg] using hlocal'
  · have hδle : δ ≤ dist x y := le_of_not_gt hxy
    have hδpow_pos : 0 < δ ^ (q : ℝ) := by
      positivity
    have hpow : δ ^ (q : ℝ) ≤ dist x y ^ (q : ℝ) := by
      gcongr
    have hfar : dist (f x) (f y) ≤ max Cnear Cfar * dist x y ^ (q : ℝ) := by
      calc
        dist (f x) (f y) ≤ D := hdiam x y
        _ = (D / δ ^ (q : ℝ)) * δ ^ (q : ℝ) := by
              field_simp [hδpow_pos.ne']
        _ ≤ (D / δ ^ (q : ℝ)) * dist x y ^ (q : ℝ) := by
              gcongr
        _ = Cfar * dist x y ^ (q : ℝ) := rfl
        _ ≤ max Cnear Cfar * dist x y ^ (q : ℝ) := by
              gcongr
              exact le_max_right _ _
    have hfar' :
        ENNReal.ofReal (dist (f x) (f y)) ≤
          ENNReal.ofReal (max Cnear Cfar * dist x y ^ (q : ℝ)) :=
      ENNReal.ofReal_le_ofReal hfar
    simpa [edist_dist, ENNReal.ofReal_mul, ENNReal.ofReal_rpow_of_nonneg] using hfar'

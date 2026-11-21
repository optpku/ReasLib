module

public import Mathlib.Topology.MetricSpace.Holder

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

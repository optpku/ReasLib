/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.SetBernoulli
public import ReasLib.MeasureTheory.MeasurableSpace.Set
public import ReasLib.Probability.Independence.Blocks
import Mathlib.Probability.Independence.InfinitePi
import ReasLib.Analysis.Real.UnitInterval
meta import Mathlib.Tactic.FinCases

/-!
# Finite patterns under set-Bernoulli laws

Under a set-Bernoulli law, membership coordinates in a block are independent
of those in its complement. Consequently, deleting the block from the random
set gives events that factor against prescribed patterns inside the block.
For a parameter strictly between zero and one, every pattern on a finite
block of the underlying set has positive probability.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 2.
-/

public section

open MeasureTheory unitInterval
open scoped unitInterval

namespace ProbabilityTheory

/-- Under the Bernoulli product law on predicate-valued configurations, the coordinates indexed by
`F` are independent of the complementary coordinates indexed by `Fᶜ`. -/
lemma indepFun_memBlock_memBlockCompl
    {α : Type*} [Countable α] (u F : Set α) (p : unitInterval) :
    let ν : α → Measure Prop := fun i : α ↦
      toNNReal p • Measure.dirac (i ∈ u) + toNNReal (σ p) • Measure.dirac False
    IndepFun
      (fun q : α → Prop ↦ fun e : {x // x ∈ F} ↦ q e)
      (fun q : α → Prop ↦ fun e : {x // x ∉ F} ↦ q e)
      (Measure.infinitePi ν) := by
  classical
  let ν : α → Measure Prop := fun i : α ↦
    toNNReal p • Measure.dirac (i ∈ u) + toNNReal (σ p) • Measure.dirac False
  let blocks : Fin 2 → Set α := fun b ↦ if b = 0 then F else {x | x ∉ F}
  have hdisjoint : Pairwise fun k l ↦ Disjoint (blocks k) (blocks l) := by
    intro k l hkl
    fin_cases k <;> fin_cases l
    · cases (hkl rfl)
    · rw [Set.disjoint_left]
      intro x hxF hxCompl
      exact hxCompl hxF
    · rw [Set.disjoint_left]
      intro x hxCompl hxF
      exact hxCompl hxF
    · cases (hkl rfl)
  have hind :
      iIndepFun (fun i (q : α → Prop) ↦ q i) (Measure.infinitePi ν) := by
    -- Proof comment: the Bernoulli product law is an independent product of one-coordinate laws.
    exact iIndepFun_infinitePi (P := ν) (fun _ ↦ measurable_id)
  have hblock :
      iIndepFun (fun b (q : α → Prop) (j : blocks b) ↦ q j) (Measure.infinitePi ν) := by
    -- Group the coordinates into the block `F` and its complement `Fᶜ`.
    refine iIndepFun_block_of_pairwise_disjoint_blocks (μ := Measure.infinitePi ν)
      (X := fun i (q : α → Prop) ↦ q i) blocks hdisjoint hind (measurable_pi_apply ·)
  exact hblock.indepFun (i := 0) (j := 1) (by decide)

/-- Under the Bernoulli law on a countable set of coordinates, a measurable event evaluated
after removing the block `F` is independent of the prescribed pattern `A` on `F`. -/
lemma setBernoulli_sdiff_preimage_inter_pattern
    {α : Type*} [Countable α] (u : Set α) (p : unitInterval)
    {F A : Set α} {E0 : Set (Set α)} (hE0 : MeasurableSet E0) :
    setBernoulli u p (((fun cfg : Set α ↦ cfg \ F) ⁻¹' E0) ∩ {cfg | cfg ∩ F = A}) =
      setBernoulli u p ((fun cfg : Set α ↦ cfg \ F) ⁻¹' E0) *
        setBernoulli u p {cfg | cfg ∩ F = A} := by
  let insideEvent : Set (F → Prop) := (Set.supportedSetOf F) ⁻¹' {A}
  let outsideEvent : Set ({a // a ∉ F} → Prop) :=
    (Set.supportedSetOf {a : α | a ∉ F}) ⁻¹' E0
  have hInside : MeasurableSet insideEvent :=
    measurableSet_preimage (measurable_supportedSetOf F) (MeasurableSet.singleton A)
  have hOutside : MeasurableSet outsideEvent :=
    measurableSet_preimage (measurable_supportedSetOf {a : α | a ∉ F}) hE0
  have inside_preimage :
      (fun q : α → Prop ↦ {a | q a}) ⁻¹' {cfg | cfg ∩ F = A} =
        (fun q : α → Prop ↦ fun a : F ↦ q a) ⁻¹' insideEvent := by
    ext q
    change ({a | q a} ∩ F = A) ↔ Set.supportedSetOf F (fun a : F ↦ q a) ∈ ({A} : Set (Set α))
    rw [Set.supportedSetOf_restrict_eq_inter, Set.mem_singleton_iff]
  have outside_preimage :
      (fun q : α → Prop ↦ {a | q a}) ⁻¹' ((fun cfg : Set α ↦ cfg \ F) ⁻¹' E0) =
        (fun q : α → Prop ↦ fun a : {a // a ∉ F} ↦ q a) ⁻¹' outsideEvent := by
    ext q
    change {a | q a} \ F ∈ E0 ↔
      Set.supportedSetOf {a : α | a ∉ F} (fun a : {a // a ∉ F} ↦ q a) ∈ E0
    rw [Set.supportedSetOf_restrict_compl_eq_diff]
  simp only [setBernoulli_apply', Set.preimage_inter, inside_preimage, outside_preimage]
  exact (indepFun_memBlock_memBlockCompl u F p).symm.measure_inter_preimage_eq_mul
    outsideEvent insideEvent hOutside hInside

private lemma pattern_preimage_cylinder {ι : Type*} {F A : Set ι}
    (hFfin : F.Finite) (hA : A ⊆ F) :
    MeasurableEquiv.setOfPred ⁻¹' {s : Set ι | s ∩ F = A} =
      cylinder (α := fun _ : ι ↦ Prop) hFfin.toFinset
        {fun e : hFfin.toFinset ↦ e.1 ∈ A} := by
  classical
  -- Restricting the indicator field to the finite block records exactly the prescribed pattern.
  ext q
  rw [Set.mem_preimage, mem_cylinder, Set.mem_singleton_iff]
  change ({e | q e} ∩ F = A) ↔ (fun e : hFfin.toFinset ↦ q e.1) = (fun e ↦ e.1 ∈ A)
  constructor
  · intro hq
    funext e
    have heF : e.1 ∈ F := hFfin.mem_toFinset.mp e.2
    have hmem := Set.ext_iff.mp hq e.1
    exact propext (by simpa [heF] using hmem)
  · intro hq
    ext e
    change (q e ∧ e ∈ F) ↔ e ∈ A
    by_cases heF : e ∈ F
    · have hpattern := congrFun hq ⟨e, hFfin.mem_toFinset.mpr heF⟩
      change q e = (e ∈ A) at hpattern
      simpa only [heF, and_true] using Iff.of_eq hpattern
    · have heA : e ∉ A := fun heA ↦ heF (hA heA)
      simp [heF, heA]

/-- Under the set-Bernoulli law on `U` with parameter different from both endpoints, every
pattern `A ⊆ F` on a finite block `F ⊆ U` has positive mass. -/
lemma setBernoulli_inter_eq_pos {ι : Type*} (U : Set ι) (p : unitInterval)
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) {F A : Set ι}
    (hFfin : F.Finite) (hA : A ⊆ F) (hF : F ⊆ U) :
    0 < setBernoulli U p {s | s ∩ F = A} := by
  classical
  let ν : ι → Measure Prop := fun e ↦
    toNNReal p • Measure.dirac (e ∈ U) + toNNReal (σ p) • Measure.dirac False
  let pattern : hFfin.toFinset → Prop := fun e ↦ e.1 ∈ A
  rw [setBernoulli_apply']
  change 0 < Measure.infinitePi ν (MeasurableEquiv.setOfPred ⁻¹' {s | s ∩ F = A})
  rw [pattern_preimage_cylinder hFfin hA]
  change 0 < Measure.infinitePi ν (cylinder hFfin.toFinset {pattern})
  rw [Measure.infinitePi_cylinder ν (MeasurableSet.singleton pattern),
    Measure.pi_singleton (μ := fun e : hFfin.toFinset ↦ ν e.1) pattern]
  apply CanonicallyOrderedAdd.prod_pos.mpr
  intro e _
  -- Each coordinate contributes the positive weight of its prescribed outcome.
  have heU : e.1 ∈ U := hF (hFfin.mem_toFinset.mp e.2)
  simp only [ν, pattern, Measure.add_apply, Measure.coe_nnreal_smul_apply]
  by_cases heA : e.1 ∈ A
  · simpa [heA, heU] using ENNReal.coe_pos.mpr (toNNReal_pos_of_ne_zero p hp0)
  · simpa [heA, heU] using ENNReal.coe_pos.mpr (toNNReal_symm_pos_of_ne_one p hp1)

/-- A random set with set-Bernoulli law on `U` at a parameter different from both endpoints
realizes each prescribed pattern `A ⊆ F` on a finite block `F ⊆ U` with positive probability. -/
lemma IsSetBernoulli.measure_inter_eq_pos {ι Ω : Type*} [MeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) (X : Ω → Set ι) (p : unitInterval)
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) {U : Set ι}
    (hX : IsSetBernoulli X U p (μ : Measure Ω))
    {F A : Set ι} (hFfin : F.Finite) (hA : A ⊆ F) (hF : F ⊆ U) :
    0 < (μ : Measure Ω) {ω | X ω ∩ F = A} := by
  have hpattern : MeasurableSet {s : Set ι | s ∩ F = A} := by
    -- The event pulls back along the indicator equivalence to a measurable finite cylinder.
    apply (MeasurableEquiv.setOfPred (α := ι)).measurableSet_preimage.mp
    rw [pattern_preimage_cylinder hFfin hA]
    exact (MeasurableSet.singleton _).preimage (Finset.measurable_restrict _)
  rw [HasLaw.measure_eq hX hpattern]
  exact setBernoulli_inter_eq_pos U p hp0 hp1 hFfin hA hF

/-- A finite block `F ⊆ U` is contained in a random set with set-Bernoulli law on `U` with
positive probability when the parameter differs from both endpoints. -/
lemma IsSetBernoulli.measure_subset_pos {ι Ω : Type*} [MeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) (X : Ω → Set ι) (p : unitInterval)
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) {U : Set ι}
    (hX : IsSetBernoulli X U p (μ : Measure Ω))
    {F : Set ι} (hFfin : F.Finite) (hF : F ⊆ U) :
    0 < (μ : Measure Ω) {ω | F ⊆ X ω} := by
  simpa only [Set.inter_eq_right] using
    IsSetBernoulli.measure_inter_eq_pos μ X p hp0 hp1 hX hFfin Set.Subset.rfl hF

/-- A finite block `F ⊆ U` has empty intersection with a random set with set-Bernoulli law on
`U` with positive probability when the parameter differs from both endpoints. -/
lemma IsSetBernoulli.measure_inter_eq_empty_pos {ι Ω : Type*} [MeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) (X : Ω → Set ι) (p : unitInterval)
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) {U : Set ι}
    (hX : IsSetBernoulli X U p (μ : Measure Ω))
    {F : Set ι} (hFfin : F.Finite) (hF : F ⊆ U) :
    0 < (μ : Measure Ω) {ω | X ω ∩ F = ∅} :=
  IsSetBernoulli.measure_inter_eq_pos μ X p hp0 hp1 hX hFfin (Set.empty_subset F) hF

end ProbabilityTheory

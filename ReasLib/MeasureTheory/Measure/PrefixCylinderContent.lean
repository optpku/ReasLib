/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.MeasurableSpace.PrefixCylinders
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Bernoulli content on prefix cylinders

A probability mass function on an alphabet with measurable singletons
defines an additive content on prefix cylinders of infinite sequences.
This is the product content with the same coordinate measure at every
index. The cylinder fixed by a finite word has content equal to the
product of the probability masses of its letters.
-/

@[expose] public section

universe u

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace PMF

/-- The Bernoulli additive content on prefix cylinders over an alphabet with measurable
singletons is the product content of the constant family of measures associated to `p`. -/
noncomputable def prefixCylinderContent {E : Type u} [MeasurableSpace E]
    [MeasurableSingletonClass E] (p : PMF E) :
    AddContent ℝ≥0∞ (prefixCylinderFamily E) where
  toFun := ⇑(piContent (fun _ : ℕ ↦ p.toMeasure))
  empty' := addContent_empty (m := piContent (fun _ : ℕ ↦ p.toMeasure))
  sUnion' I hI hdis hmem :=
    addContent_sUnion (I := I) (m := piContent (fun _ : ℕ ↦ p.toMeasure))
      (fun _ hs ↦ prefixCylinderFamily_subset_measurableCylinders (hI hs))
      hdis
      (prefixCylinderFamily_subset_measurableCylinders hmem)

/-- On any set of sequences, the prefix-cylinder content evaluates to the product content
of the constant family of measures `p.toMeasure`. -/
theorem prefixCylinderContent_apply {E : Type u} [MeasurableSpace E]
    [MeasurableSingletonClass E] (p : PMF E) (s : Set (ℕ → E)) :
    prefixCylinderContent p s = piContent (fun _ : ℕ ↦ p.toMeasure) s :=
  rfl

private theorem prefixCylinderContent_apply_word_aux {E : Type u} [MeasurableSpace E]
    [MeasurableSingletonClass E] (p : PMF E) (n : ℕ) (x : Fin n → E) :
    prefixCylinderContent p {ω : ℕ → E | ∀ i : Fin n, ω i = x i} = ∏ i, p (x i) := by
  let y : ∀ i : Finset.range n, E := fun i ↦ x ⟨i, Finset.mem_range.mp i.2⟩
  have hset :
      {ω : ℕ → E | ∀ i : Fin n, ω i = x i} =
        cylinder (Finset.range n) ({y} : Set (∀ i : Finset.range n, E)) :=
    prefix_eq_cylinder_singleton x
  rw [hset, prefixCylinderContent_apply]
  calc
    piContent (fun _ : ℕ ↦ p.toMeasure) (cylinder (Finset.range n) {y}) =
        Measure.pi (fun _ : Finset.range n ↦ p.toMeasure) {y} :=
      piContent_cylinder (fun _ : ℕ ↦ p.toMeasure) (MeasurableSet.singleton y)
    _ = ∏ i : Finset.range n, p.toMeasure ({y i} : Set E) :=
      Measure.pi_singleton (fun _ : Finset.range n ↦ p.toMeasure) y
    _ = ∏ i : Fin n, p.toMeasure ({x i} : Set E) := by
      refine Fintype.prod_equiv
        (Fin.equivSubtype.trans (Equiv.subtypeEquivRight fun i ↦ by simp)).symm
        (fun i ↦ p.toMeasure ({y i} : Set E))
        (fun i ↦ p.toMeasure ({x i} : Set E))
        ?_
      intro i
      simp [y]
    _ = ∏ i : Fin n, p (x i) := by
      refine Finset.prod_congr rfl ?_
      intro i _
      exact p.toMeasure_apply_singleton (x i) (measurableSet_singleton (x i))

/-- On the prefix cylinder determined by a word of length `n + 1`, the Bernoulli content
is the product of the corresponding one-step masses. -/
theorem prefixCylinderContent_apply_word {E : Type u} [MeasurableSpace E]
    [MeasurableSingletonClass E] (p : PMF E) (n : ℕ) (x : Fin (n + 1) → E) :
    prefixCylinderContent p {ω : ℕ → E | ∀ i : Fin (n + 1), ω i = x i} = ∏ i, p (x i) :=
  prefixCylinderContent_apply_word_aux p (n + 1) x

end PMF

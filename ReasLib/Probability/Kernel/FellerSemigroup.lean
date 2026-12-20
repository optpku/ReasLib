/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.MarkovSemigroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Feller semigroups

A Feller semigroup is a Markov semigroup indexed by nonnegative real time whose
expectation operators preserve continuous real functions vanishing at infinity
and converge pointwise to the identity at time zero. The module defines this
action on `C₀(E, ℝ)` and gives the constant identity family as an example on a
Borel state space.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 21.
-/

public section

open Filter MeasureTheory
open scoped NNReal Topology ZeroAtInfty

noncomputable section

universe u

variable {E : Type u} [TopologicalSpace E] [MeasurableSpace E]

namespace ProbabilityTheory

/-- A Feller semigroup on a topological measurable state space is a Markov semigroup of transition
kernels whose kernel expectation operators preserve real-valued
`C₀(E)` and converge pointwise to the identity as `t → 0`. -/
class IsFellerSemigroup (κ : NNReal → Kernel E E) : Prop extends _root_.IsMarkovSemigroup κ where
  /-- For every `t` and `f : C₀(E, ℝ)`, the kernel expectation `x ↦ ∫ y, f y ∂ κ t x` is
  continuous. -/
  mapZeroAtInfty_continuous (t : NNReal) (f : C₀(E, ℝ)) :
    Continuous fun x ↦ ∫ y, f y ∂ κ t x
  /-- For every `t` and `f : C₀(E, ℝ)`, the kernel expectation `x ↦ ∫ y, f y ∂ κ t x` vanishes at
  infinity. -/
  mapZeroAtInfty_zeroAtInfty (t : NNReal) (f : C₀(E, ℝ)) :
    Tendsto (fun x ↦ ∫ y, f y ∂ κ t x) (cocompact E) (𝓝 0)
  /-- For every `f : C₀(E, ℝ)` and `x : E`, the kernel expectation converges to `f x` as
  `t → 0`. -/
  continuousAt_zero (f : C₀(E, ℝ)) (x : E) :
    Tendsto (fun t : NNReal ↦ ∫ y, f y ∂ κ t x) (𝓝 0) (𝓝 (f x))

section

variable [BorelSpace E]

/-- On a Borel state space, integrating a `C₀(E, ℝ)` function against the identity kernel
recovers evaluation at the base point. -/
@[simp] theorem Kernel.integral_id_zeroAtInfty (f : C₀(E, ℝ)) (x : E) :
    ∫ y, f y ∂ (Kernel.id : Kernel E E) x = f x := by
  rw [Kernel.id_apply]
  simpa using integral_dirac' f x f.continuous.stronglyMeasurable

/-- On a Borel state space, the constant identity kernel family is a Feller semigroup. -/
instance instIsFellerSemigroupId :
    IsFellerSemigroup (fun _ : NNReal ↦ (Kernel.id : Kernel E E)) where
  toIsMarkovSemigroup :=
    { isMarkovKernel := fun _ ↦ inferInstanceAs (IsMarkovKernel (Kernel.id : Kernel E E))
      zero_eq := rfl
      comp_eq := fun _ _ ↦ Kernel.id_comp _ }
  mapZeroAtInfty_continuous t f := by
    simpa only [Kernel.integral_id_zeroAtInfty] using (map_continuous f)
  mapZeroAtInfty_zeroAtInfty t f := by
    simpa only [Kernel.integral_id_zeroAtInfty] using (zero_at_infty f)
  continuousAt_zero f x := by
    simpa only [Kernel.integral_id_zeroAtInfty] using
      (tendsto_const_nhds : Tendsto (fun _ : NNReal ↦ f x) (𝓝 0) (𝓝 (f x)))

end

namespace IsFellerSemigroup

variable {κ : NNReal → Kernel E E} [hκ : IsFellerSemigroup κ]

/-- The canonical action of a Feller semigroup on `C₀(E, ℝ)` is given by kernel expectation. -/
@[expose] def mapZeroAtInfty (κ : NNReal → Kernel E E) [IsFellerSemigroup κ]
    (t : NNReal) (f : C₀(E, ℝ)) : C₀(E, ℝ) :=
  let hκ : IsFellerSemigroup κ := inferInstance
  { toFun := fun x ↦ ∫ y, f y ∂ κ t x
    continuous_toFun := hκ.mapZeroAtInfty_continuous t f
    zero_at_infty' := hκ.mapZeroAtInfty_zeroAtInfty t f }

/-- Evaluating the Feller operator at `x` gives the kernel expectation against the row `κ t x`. -/
@[simp] theorem mapZeroAtInfty_apply (t : NNReal) (f : C₀(E, ℝ)) (x : E) :
    mapZeroAtInfty κ t f x = ∫ y, f y ∂ κ t x :=
  rfl

/-- Evaluated at a fixed state `x`, the Feller operators converge to `f x` as `t → 0`. -/
theorem tendsto_mapZeroAtInfty_zero_apply (f : C₀(E, ℝ)) (x : E) :
    Tendsto (fun t : NNReal ↦ mapZeroAtInfty κ t f x) (𝓝 0) (𝓝 (f x)) := by
  simpa [mapZeroAtInfty_apply] using hκ.continuousAt_zero f x

end IsFellerSemigroup

end ProbabilityTheory

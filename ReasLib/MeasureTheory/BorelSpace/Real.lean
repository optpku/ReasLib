/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.CompleteLattice
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Filter
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.MeasureTheory.Measure.OuterMeasure
public import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Topology.Algebra.Order.Archimedean
import ReasLib.MeasureTheory.MeasurableSpace.Cardinality

/-!
# Borel measurability on the real line

The sign function is Borel measurable, and a Borel real-valued function is measurable
for the σ-algebra pulled back along absolute value exactly when it is even. The module
also gives counterexamples involving the powerset σ-algebra and preservation of
measurability under almost-everywhere equality. Half-open intervals with rational
endpoints generate the real Borel σ-algebra in either endpoint convention.
-/

public section

open scoped MeasureTheory

/-- The real sign function is Borel measurable. -/
theorem Real.measurable_sign : Measurable (Real.sign : ℝ → ℝ) := by
  refine Measurable.piecewise measurableSet_Iio measurable_const ?_
  exact Measurable.piecewise measurableSet_Ioi measurable_const measurable_const

/-- The pointwise sign of a measurable real-valued function is measurable. -/
theorem Measurable.real_sign {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    (hX : Measurable X) : Measurable fun ω ↦ Real.sign (X ω) :=
  Real.measurable_sign.comp hX

private theorem Real.borel_ne_top : borel ℝ ≠ ⊤ := by
  intro htop
  obtain ⟨s, hs⟩ := MeasurableSpace.exists_notMeasurableSet_real
  apply hs
  change @MeasurableSet ℝ (borel ℝ) s
  rw [htop]
  exact MeasurableSpace.measurableSet_top

/-- The identity map on `ℝ` from the Borel σ-algebra to the powerset σ-algebra is
not measurable. -/
theorem Real.not_measurable_id_to_top : ¬ @Measurable ℝ ℝ (borel ℝ) ⊤ id := by
  intro h
  apply Real.borel_ne_top
  apply top_unique
  intro s hs
  simpa only [Set.preimage_id] using h hs

/-- A Borel measurable map `g : ℝ → ℝ` is measurable with respect to the pullback of the
real Borel σ-algebra along absolute value if and only if `g` is even.

Pullback measurability makes `g` constant on the fibers of absolute value, which contain both
`x` and `-x`. Conversely, evenness gives `g ∘ abs = g`, so measurability follows by composition
with absolute value from the pullback σ-algebra. -/
theorem Real.measurable_comap_abs_iff_even (g : ℝ → ℝ) (hg : Measurable g) :
    Measurable[MeasurableSpace.comap abs (borel ℝ)] g ↔ Function.Even g := by
  constructor
  · intro h x
    have hfactor : Function.FactorsThrough g abs := h.factorsThrough
    exact hfactor (abs_neg x)
  · intro h
    have hcomp : g ∘ abs = g := by
      funext x
      change g (abs x) = g x
      by_cases hx : 0 ≤ x
      · rw [abs_of_nonneg hx]
      · rw [abs_of_neg (lt_of_not_ge hx)]
        exact h x
    simpa only [hcomp] using hg.comp (comap_measurable abs)

/-- For some measure on `ℝ`, a real function can agree almost everywhere with a Borel-measurable
real function and still fail to be Borel measurable. The zero measure and the indicator of a
non-Borel set give such an example. -/
theorem Real.exists_ae_eq_not_measurable :
    ∃ (μ : MeasureTheory.Measure ℝ) (f g : ℝ → ℝ),
      Measurable f ∧ g =ᵐ[μ] f ∧ ¬ Measurable g := by
  obtain ⟨s, hs⟩ := MeasurableSpace.exists_notMeasurableSet_real
  refine ⟨0, (fun _ ↦ (0 : ℝ)), s.indicator (fun _ ↦ (1 : ℝ)), measurable_const, ?_, ?_⟩
  · simp [MeasureTheory.ae_zero, Filter.EventuallyEq]
  · intro hg
    exact hs ((measurable_indicator_const_iff (1 : ℝ)).1 hg)

open Set

/-- Rational intervals `(a, b]` generate the Borel
`σ`-algebra on `ℝ`. -/
lemma borel_real_eq_generateFrom_rational_ioc :
    borel ℝ =
      MeasurableSpace.generateFrom
        {S : Set ℝ | ∃ a b : ℚ, a < b ∧ Ioc (a : ℝ) (b : ℝ) = S} := by
  -- Apply the dense-endpoint interval theorem with the rational points.
  rw [Rat.denseRange_cast.borel_eq_generateFrom_Ioc_mem (α := ℝ)]
  congr 1
  ext S
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hab, hS⟩
    exact ⟨a, b, by exact_mod_cast hab, hS⟩
  · rintro ⟨a, b, hab, hS⟩
    exact ⟨a, ⟨a, rfl⟩, b, ⟨b, rfl⟩, by exact_mod_cast hab, hS⟩

/-- Rational intervals `[a, b)` generate the Borel
`σ`-algebra on `ℝ`. -/
lemma Real.borel_eq_generateFrom_Ico_rat :
    borel ℝ =
      MeasurableSpace.generateFrom
        {S : Set ℝ | ∃ a b : ℚ, a < b ∧ Ico (a : ℝ) (b : ℝ) = S} := by
  -- Apply the dense-endpoint interval theorem with the rational points.
  rw [Rat.denseRange_cast.borel_eq_generateFrom_Ico_mem (α := ℝ)]
  congr 1
  ext S
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hab, hS⟩
    exact ⟨a, b, by exact_mod_cast hab, hS⟩
  · rintro ⟨a, b, hab, hS⟩
    exact ⟨a, ⟨a, rfl⟩, b, ⟨b, rfl⟩, by exact_mod_cast hab, hS⟩

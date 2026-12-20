/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Asymptotics.PolynomialBound
public import ReasLib.MeasureTheory.Function.LpSpace.Multiplier
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! # Smooth linear combinations of families of functions

A finite expression with smooth coefficients can be estimated once for many
function spaces. The coefficient functions are independent of the family index.
For polynomial estimates the exponents can differ between the summands.
-/

public section

open Filter Set
open scoped ENNReal ContDiff

namespace MeasureTheory

variable {J V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set V}

omit [NormedSpace ℝ V] in
theorem MemLp.continuousOn_mul [MeasurableSpace V] [OpensMeasurableSpace V]
    {μ : Measure V} {K : Set V} {p : ℝ≥0∞} {u a : V → ℝ}
    (hu : MemLp u p (μ.restrict K)) (ha : ContinuousOn a K)
    (hK : IsCompact K) (hm : MeasurableSet K) :
    MemLp (fun x => a x * u x) p (μ.restrict K) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ha
  exact (memLp_top_of_bound (ha.aestronglyMeasurable hm) C
    ((ae_restrict_mem hm).mono hC)).fun_mul hu

omit [NormedSpace ℝ V] in
theorem MemLp.continuousOn_mul_of_ae_zero_off [MeasurableSpace V] [OpensMeasurableSpace V]
    {μ : Measure V} {K : Set V} {p : ℝ≥0∞} {u a : V → ℝ}
    (hu : MemLp u p μ) (ha : ContinuousOn a K) (hK : IsCompact K)
    (hm : MeasurableSet K) (hz : ∀ᵐ x ∂μ, x ∉ K → u x = 0) :
    MemLp (fun x => a x * u x) p μ :=
  ((hu.restrict K).continuousOn_mul ha hK hm).of_restrict_of_ae_zero_off hm.nullMeasurableSet
    (hz.mono fun x hx h => by rw [hx h, mul_zero])

/-- Closure of a property of families under finite linear combinations with smooth
coefficients on an open set. -/
structure IsClosedUnderSmoothLinearCombinations (U : Set V) (P : (J → V → ℝ) → Prop) : Prop where
  zero : P (fun _ _ => 0)
  add : ∀ {f g}, P f → P g → P (fun i x => f i x + g i x)
  sub : ∀ {f g}, P f → P g → P (fun i x => f i x - g i x)
  mul : ∀ {a : V → ℝ}, ContDiffOn ℝ ∞ a U → ∀ {f}, P f → P (fun i x => a x * f i x)

/-- Stability of a family property under truncation to a fixed set. -/
def IsClosedUnderIndicator {X : Type*} (K : Set X) (P : (J → X → ℝ) → Prop) : Prop :=
  ∀ ⦃f⦄, P f → P (fun i => K.indicator (f i))

namespace IsClosedUnderIndicator

variable {X : Type*} [MeasurableSpace X] {K : Set X}

theorem memLp (μ : Measure X) (hK : NullMeasurableSet K μ) (p : ℝ≥0∞) :
    IsClosedUnderIndicator K (fun f : J → X → ℝ => ∀ i, MemLp (f i) p μ) :=
  fun _ hf i => (hf i).indicator hK

theorem eLpNorm (μ : Measure X) (hK : NullMeasurableSet K μ) (p : ℝ≥0∞)
    (w : J → ℝ) (A : J → ℝ≥0∞) :
    IsClosedUnderIndicator K (fun f : J → X → ℝ =>
      ENNReal.HasPolynomialBound w A (fun i => MeasureTheory.eLpNorm (f i) p μ)) :=
  fun f hf => hf.mono fun i => eLpNorm_indicator_le (f i) hK

end IsClosedUnderIndicator

namespace IsClosedUnderSmoothLinearCombinations

variable {P : (J → V → ℝ) → Prop}

theorem indicator_mul (h : IsClosedUnderSmoothLinearCombinations U P)
    {K : Set V} (hi : IsClosedUnderIndicator K P) {a : V → ℝ} (ha : ContDiffOn ℝ ∞ a U)
    {f : J → V → ℝ} (hf : P f) :
    P (fun i x => K.indicator a x * f i x) := by
  have he : (fun i x => K.indicator a x * f i x) =
      fun i => K.indicator (fun x => a x * f i x) := by
    funext i x
    by_cases hx : x ∈ K <;> simp [hx]
  rw [he]
  exact hi (h.mul ha hf)

theorem sum (h : IsClosedUnderSmoothLinearCombinations U P)
    {κ : Type*} [Fintype κ] (f : κ → J → V → ℝ) (hf : ∀ k, P (f k)) :
    P (fun i x => ∑ k, f k i x) := by
  classical
  suffices ∀ s : Finset κ, P (fun i x => ∑ k ∈ s, f k i x) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using h.zero
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact h.add (hf k) ih

theorem ae_zero [MeasurableSpace V] (μ : Measure V) :
    IsClosedUnderSmoothLinearCombinations U
      (fun f : J → V → ℝ => ∀ i, f i =ᵐ[μ] (fun _ => 0)) where
  zero _ := EventuallyEq.rfl
  add hf hg i := by
    filter_upwards [hf i, hg i] with x hx hy
    simp only [hx, hy, zero_add]
  sub hf hg i := by
    filter_upwards [hf i, hg i] with x hx hy
    simp only [hx, hy, sub_self]
  mul _ _ hf i := by
    filter_upwards [hf i] with x hx
    simp only [hx, mul_zero]

theorem memLp [MeasurableSpace V] [OpensMeasurableSpace V]
    (μ : Measure V) {K : Set V} (hK : IsCompact K) (hm : MeasurableSet K) (hKU : K ⊆ U)
    (p : ℝ≥0∞) :
    IsClosedUnderSmoothLinearCombinations U
      (fun f : J → V → ℝ => ∀ i, MemLp (f i) p (μ.restrict K)) where
  zero _ := MemLp.zero
  add hf hg i := (hf i).add (hg i)
  sub hf hg i := (hf i).sub (hg i)
  mul ha _ hf i := (hf i).continuousOn_mul (ha.continuousOn.mono hKU) hK hm

theorem eLpNorm [MeasurableSpace V] [OpensMeasurableSpace V]
    (μ : Measure V) {K : Set V} (hK : IsCompact K) (hm : MeasurableSet K) (hKU : K ⊆ U)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {w : J → ℝ} (hw : ∀ i, 1 ≤ w i) (A : J → ℝ≥0∞) :
    IsClosedUnderSmoothLinearCombinations U (fun f : J → V → ℝ =>
      ENNReal.HasPolynomialBound w A (fun i => MeasureTheory.eLpNorm (f i) p (μ.restrict K))) where
  zero := ENNReal.HasPolynomialBound.of_le fun i => by simp
  add hf hg := (hf.add hg hw).mono fun _ => eLpNorm_add_le hp
  sub hf hg := (hf.add hg hw).mono fun _ => eLpNorm_sub_le hp
  mul ha f hf := by
    obtain ⟨C, hC, h⟩ := hK.exists_eLpNorm_smul_le (E := ℝ) hm (ha.continuousOn.mono hKU)
    exact (hf.const_mul hC.le).mono fun i => h μ p (f i)

end IsClosedUnderSmoothLinearCombinations

end MeasureTheory

namespace ENNReal.HasPolynomialBound

open MeasureTheory

variable {J X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {p : ℝ≥0∞} {w : J → ℝ} {A : J → ℝ≥0∞}

/-- Sum a finite family of Lᵖ estimates before choosing the common constant. -/
theorem eLpNorm_sum {κ : Type*} [Fintype κ] (hp : 1 ≤ p) (hw : ∀ i, 1 ≤ w i)
    (u : κ → J → X → E) (h : ∀ k, HasPolynomialBound w A (fun i => eLpNorm (u k i) p μ)) :
    HasPolynomialBound w A (fun i => eLpNorm (fun x => ∑ k, u k i x) p μ) := by
  refine (sum Finset.univ (fun k _ => h k) hw).mono fun i => ?_
  rw [show (fun x => ∑ k, u k i x) = ∑ k, u k i by ext x; simp only [Finset.sum_apply]]
  exact MeasureTheory.eLpNorm_sum_le hp

/-- A continuous scalar coefficient on a common compact support preserves
polynomial Lᵖ bounds without increasing the exponent. -/
theorem eLpNorm_smul_of_ae_zero_off [TopologicalSpace X] [OpensMeasurableSpace X]
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    {u : J → X → E} {K : Set X} {a : X → 𝕜}
    (hu : HasPolynomialBound w A (fun i => eLpNorm (u i) p μ))
    (hK : IsCompact K) (hm : MeasurableSet K) (ha : ContinuousOn a K)
    (hz : ∀ i, ∀ᵐ x ∂μ, x ∉ K → u i x = 0) :
    HasPolynomialBound w A (fun i => eLpNorm (fun x => a x • u i x) p μ) := by
  obtain ⟨C, hC, h⟩ := hK.exists_eLpNorm_smul_le_of_ae_zero_off (E := E) hm ha
  exact (hu.const_mul hC.le).mono fun i => h μ p (u i) (hz i)

end ENNReal.HasPolynomialBound

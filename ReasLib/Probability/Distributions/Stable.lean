/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Defs
public import ReasLib.MeasureTheory.Function.Affine
public import ReasLib.Probability.Convolution
public import ReasLib.Probability.Convolution.Real

/-!
# Stable probability laws on the real line

A non-Dirac law is broadly stable if each positive convolution power is an
affine image of the law. Strict stability uses scaling alone. The indexed
definitions specify the scaling factor `n ^ (1 / α)`, with variants that
record the bound `α ≤ 2` and variants that require only positivity of the index.

The module proves that the scale factors of a broadly stable law are positive
and that every broadly stable law is infinitely divisible.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 16.
-/

@[expose] public section

noncomputable section

namespace MeasureTheory.ProbabilityMeasure

/-- A probability law on `ℝ` is stable in the broad sense if it is not a Dirac
mass and every positive convolution power is an affine image of the original law. -/
def IsStableInBroadSense (μ : ProbabilityMeasure ℝ) : Prop :=
  (∀ x : ℝ, μ ≠ diracProba x) ∧
    ∃ a : ℕ+ → ℝ, ∃ d : ℕ+ → ℝ,
      (∀ n : ℕ+, 0 ≤ a n) ∧
        ∀ n : ℕ+, μ ^ (n : ℕ) = map μ (measurable_affineMap (a n) (d n)).aemeasurable

-- Proof sketch: unpack the second component of `IsStableInBroadSense`.
/-- A broadly stable law admits nonnegative scale factors and shifts realizing every positive
convolution power as an affine image of the original law. -/
theorem IsStableInBroadSense.exists_scale_shift
    {μ : ProbabilityMeasure ℝ} (hμ : IsStableInBroadSense μ) :
    ∃ a : ℕ+ → ℝ, ∃ d : ℕ+ → ℝ,
      (∀ n : ℕ+, 0 ≤ a n) ∧
        ∀ n : ℕ+, μ ^ (n : ℕ) = map μ (measurable_affineMap (a n) (d n)).aemeasurable :=
  hμ.2

/-- A probability law on `ℝ` is stable in the strict sense if it is not a Dirac mass and every
positive convolution power is a scaled image of the original law, with no translation term. -/
def IsStable (μ : ProbabilityMeasure ℝ) : Prop :=
  (∀ x : ℝ, μ ≠ diracProba x) ∧
    ∃ a : ℕ+ → ℝ,
      (∀ n : ℕ+, 0 ≤ a n) ∧
        ∀ n : ℕ+, μ ^ (n : ℕ) = map μ (measurable_affineMap (a n) 0).aemeasurable

-- Proof sketch: unpack the second component of `IsStable`.
/-- A strictly stable law admits nonnegative scale factors whose positive convolution powers are
obtained without any translation term. -/
theorem IsStable.exists_scale
    {μ : ProbabilityMeasure ℝ} (hμ : IsStable μ) :
    ∃ a : ℕ+ → ℝ,
      (∀ n : ℕ+, 0 ≤ a n) ∧
        ∀ n : ℕ+, μ ^ (n : ℕ) = map μ (measurable_affineMap (a n) 0).aemeasurable :=
  hμ.2

/-- A probability law on `ℝ` is stable in the broad sense with index `α ∈ (0,2]` if it is not a
Dirac mass and its positive convolution powers are obtained with the canonical scale
`n ^ (1 / α)` up to translation. -/
def IsStableInBroadSenseWithIndex (μ : ProbabilityMeasure ℝ) (α : ℝ) : Prop :=
  (∀ x : ℝ, μ ≠ diracProba x) ∧
    α ∈ Set.Ioc (0 : ℝ) 2 ∧
      ∃ d : ℕ+ → ℝ,
        ∀ n : ℕ+,
          μ ^ (n : ℕ) =
            map μ (measurable_affineMap ((n : ℝ) ^ (1 / α)) (d n)).aemeasurable

/-- A broadly stable law with index `α` admits a centering sequence whose affine rescalings realize
all positive convolution powers. -/
theorem IsStableInBroadSenseWithIndex.exists_centering
    {μ : ProbabilityMeasure ℝ} {α : ℝ} (hμ : IsStableInBroadSenseWithIndex μ α) :
    ∃ d : ℕ+ → ℝ,
      ∀ n : ℕ+,
        μ ^ (n : ℕ) =
          map μ (measurable_affineMap ((n : ℝ) ^ (1 / α)) (d n)).aemeasurable :=
  hμ.2.2

-- Proof sketch: unpack the index-range witness carried by
-- `IsStableInBroadSenseWithIndex`.
/-- The index of a broadly stable law with index belongs to `(0,2]`. -/
theorem IsStableInBroadSenseWithIndex.index_mem_Ioc
    {μ : ProbabilityMeasure ℝ} {α : ℝ} (hμ : IsStableInBroadSenseWithIndex μ α) :
    α ∈ Set.Ioc (0 : ℝ) 2 :=
  hμ.2.1

/-- A probability law on `ℝ` is stable with index `α ∈ (0,2]` if it is not a Dirac mass and its
positive convolution powers are obtained with the canonical scale `n ^ (1 / α)` and zero
translation. -/
def IsStableWithIndex (μ : ProbabilityMeasure ℝ) (α : ℝ) : Prop :=
  (∀ x : ℝ, μ ≠ diracProba x) ∧
    α ∈ Set.Ioc (0 : ℝ) 2 ∧
      ∀ n : ℕ+,
        μ ^ (n : ℕ) =
          map μ (measurable_affineMap ((n : ℝ) ^ (1 / α)) 0).aemeasurable

/-- A strictly stable law with index `α` satisfies the canonical scaling relation for every
positive convolution power. -/
theorem IsStableWithIndex.scaling
    {μ : ProbabilityMeasure ℝ} {α : ℝ} (hμ : IsStableWithIndex μ α) :
    ∀ n : ℕ+,
      μ ^ (n : ℕ) =
        map μ (measurable_affineMap ((n : ℝ) ^ (1 / α)) 0).aemeasurable :=
  hμ.2.2

-- Proof sketch: unpack the index-range witness carried by `IsStableWithIndex`.
/-- The index of a strictly stable law belongs to `(0,2]`. -/
theorem IsStableWithIndex.index_mem_Ioc
    {μ : ProbabilityMeasure ℝ} {α : ℝ} (hμ : IsStableWithIndex μ α) :
    α ∈ Set.Ioc (0 : ℝ) 2 :=
  hμ.2.1

/-- Any nonnegative scale factors realizing the positive convolution powers of a broadly stable
law as affine images are strictly positive. -/
theorem IsStableInBroadSense.scale_pos
    {μ : ProbabilityMeasure ℝ} (hμ : IsStableInBroadSense μ)
    {a d : ℕ+ → ℝ} (ha_nonneg : ∀ n : ℕ+, 0 ≤ a n)
    (hscale : ∀ n : ℕ+,
      μ ^ (n : ℕ) = map μ (measurable_affineMap (a n) (d n)).aemeasurable) :
    ∀ n : ℕ+, 0 < a n := by
  intro n
  rcases hμ with ⟨hnotDirac, _⟩
  by_contra hna
  have hzero : a n = 0 := le_antisymm (not_lt.mp hna) (ha_nonneg n)
  have hdiracPow : μ ^ (n : ℕ) = diracProba (d n) := by
    -- Zero slope collapses the affine pushforward to a Dirac mass.
    rw [hscale n, hzero]
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    change (μ : Measure ℝ).map (fun x : ℝ ↦ 0 * x + d n) = Measure.dirac (d n)
    simp [Measure.map_const]
  rcases eq_diracProba_of_convPow_eq_diracProba hdiracPow with ⟨x, hx⟩
  exact hnotDirac x hx

/-- If `μ` is stable in the broad sense, then it is infinitely divisible. -/
theorem IsStableInBroadSense.isInfinitelyDivisible
    {μ : ProbabilityMeasure ℝ} (hμ : IsStableInBroadSense μ) :
    IsInfinitelyDivisible μ := by
  rcases hμ.exists_scale_shift with ⟨a, d, ha_nonneg, hscale⟩
  have ha_pos : ∀ n : ℕ+, 0 < a n := hμ.scale_pos ha_nonneg hscale
  refine ⟨?_⟩
  intro n
  let ν : ProbabilityMeasure ℝ :=
    map μ (measurable_affineMap (a n)⁻¹ (-((a n)⁻¹ * d n) / (n : ℝ))).aemeasurable
  refine ⟨ν, ?_⟩
  -- The inverse affine normalization furnishes the desired convolution root.
  simpa [ν] using
    map_affine_inv_pow_eq_self (n := n) (a := a n) (d := d n) (ha_pos n) (hscale n)

/-- A real probability law is strictly stable with positive index `α` if it is not a
Dirac law and its `n`th convolution power is its dilation by `n^(1 / α)` for every
positive integer `n`. -/
def IsStrictlyStableWithIndex (μ : ProbabilityMeasure ℝ) (α : ℝ) : Prop :=
  0 < α ∧
    (∀ x : ℝ, μ ≠ diracProba x) ∧
      ∀ n : ℕ+,
        μ ^ (n : ℕ) =
          map μ (measurable_affineMap ((n : ℝ) ^ (1 / α)) 0).aemeasurable

/-- A real probability law is broadly stable with positive index `α` if it is not
a Dirac law and one sequence of shifts realizes every positive convolution power as
a dilation by `n^(1 / α)` followed by the corresponding shift. -/
def IsBroadlyStableWithIndex (μ : ProbabilityMeasure ℝ) (α : ℝ) : Prop :=
  0 < α ∧
    (∀ x : ℝ, μ ≠ diracProba x) ∧
      ∃ d : ℕ+ → ℝ,
        ∀ n : ℕ+,
          μ ^ (n : ℕ) =
            map μ (measurable_affineMap ((n : ℝ) ^ (1 / α)) (d n)).aemeasurable

variable {μ : ProbabilityMeasure ℝ} {α : ℝ}

namespace IsStrictlyStableWithIndex

/-- The `n`th convolution power of a strictly stable law of index `α` is its dilation
by `n^(1 / α)`. -/
theorem scaling (hμ : IsStrictlyStableWithIndex μ α) (n : ℕ+) :
    μ ^ (n : ℕ) = map μ (measurable_affineMap ((n : ℝ) ^ (1 / α)) 0).aemeasurable :=
  hμ.2.2 n

/-- A strictly stable law with index at most two satisfies the bounded-index stability
predicate. -/
theorem toIsStableWithIndex
    (hμ : IsStrictlyStableWithIndex μ α) (hα : α ≤ 2) :
    IsStableWithIndex μ α :=
  ⟨hμ.2.1, ⟨hμ.1, hα⟩, hμ.2.2⟩

end IsStrictlyStableWithIndex

namespace IsBroadlyStableWithIndex

/-- For a broadly stable law of index `α`, one centering sequence realizes all positive
convolution powers as affine images with scale `n^(1 / α)`. -/
theorem exists_centering (hμ : IsBroadlyStableWithIndex μ α) :
    ∃ d : ℕ+ → ℝ, ∀ n : ℕ+,
      μ ^ (n : ℕ) = map μ (measurable_affineMap ((n : ℝ) ^ (1 / α)) (d n)).aemeasurable :=
  hμ.2.2

/-- A broadly stable law with index at most two satisfies the bounded-index broad
stability predicate. -/
theorem toIsStableInBroadSenseWithIndex
    (hμ : IsBroadlyStableWithIndex μ α) (hα : α ≤ 2) :
    IsStableInBroadSenseWithIndex μ α :=
  ⟨hμ.2.1, ⟨hμ.1, hα⟩, hμ.2.2⟩

end IsBroadlyStableWithIndex

end MeasureTheory.ProbabilityMeasure

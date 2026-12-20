/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Fourier.RealBasis
public import Mathlib.Data.PNat.Equiv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Real Fourier series on the unit interval

Square-summable sine and cosine coefficients synthesize a function in real
`L²([0, 1])`, with the zeroth cosine coefficient giving the constant
mode. The synthesis map agrees with the inverse of the Hilbert basis
coordinate map. Every function in this space has a unique expansion,
and Parseval's identity expresses its squared norm as the sum of the
squared coefficients.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 7.
-/

@[expose] public section

namespace RealFourier

open MeasureTheory Equiv
open scoped lp

noncomputable section

/-- The coefficient space for real Fourier series on `[0,1]`: sine coefficients are
indexed by positive frequencies `n : ℕ+`, while cosine coefficients are indexed by `ℕ` and use
`b 0` for the normalized constant mode. -/
abbrev Coefficients :=
  ℓ²(ℕ+, ℝ) × ℓ²(ℕ, ℝ)

/-- The positive-frequency Fourier summand determined by sine coefficients `a` and cosine
coefficients `b`, where `b 0` is reserved for the constant term. -/
def summand (coeffs : Coefficients) (n : ℕ+) : L2 :=
  coeffs.1 n • sine n + coeffs.2 n • cosine n

/-- The real Fourier series on `[0,1]` attached to the coefficient vector
`coeffs = (a, b) : ℓ²(ℕ+, ℝ) × ℓ²(ℕ, ℝ)`, where `a n` is the coefficient of `Sₙ` for the
positive frequency `n : ℕ+`, and `b 0` is the coefficient of the normalized constant mode `1`
(equivalently, `(b 0 / Real.sqrt 2)` is the coefficient of `C₀`). -/
def synthesis (coeffs : Coefficients) : L2 :=
  coeffs.2 0 • constant + ∑' n : ℕ+, summand coeffs n

/-- The positive-frequency Fourier summand is additive in the
coefficient vector. -/
lemma summand_add (coeffs₁ coeffs₂ : Coefficients) (n : ℕ+) :
    summand (coeffs₁ + coeffs₂) n =
      summand coeffs₁ n + summand coeffs₂ n := by
  -- Expanding the definition leaves only distributivity of scalar multiplication over addition.
  change
    ((coeffs₁.1 n + coeffs₂.1 n) • sine n + (coeffs₁.2 n + coeffs₂.2 n) • cosine n) =
      (coeffs₁.1 n • sine n + coeffs₁.2 n • cosine n) +
        (coeffs₂.1 n • sine n + coeffs₂.2 n • cosine n)
  rw [add_smul, add_smul]
  abel_nf

/-- The positive-frequency Fourier summand is homogeneous in the
coefficient vector. -/
lemma summand_smul (c : ℝ) (coeffs : Coefficients) (n : ℕ+) :
    summand (c • coeffs) n = c • summand coeffs n := by
  -- Expanding the definition leaves only associativity of scalar multiplication.
  simp [summand, smul_add, smul_smul]

/-- The trigonometric index type is the disjoint union of the constant
mode, the sine modes, and the cosine modes. -/
private theorem fourierIndexEquiv_left_inv :
    Function.LeftInverse
      (fun x : Unit ⊕ (ℕ ⊕ ℕ) ↦
        match x with
        | Sum.inl _ => Mode.constant
        | Sum.inr (Sum.inl n) => Mode.sine n
        | Sum.inr (Sum.inr n) => Mode.cosine n)
      (fun i : Mode ↦
        match i with
        | .constant => Sum.inl ()
        | .sine n => Sum.inr (Sum.inl n)
        | .cosine n => Sum.inr (Sum.inr n)) := by
  -- The inverse map is defined by cases on the three constructors.
  intro i
  cases i <;> rfl

/-- The disjoint-union coding of `Mode` is
right-inverse to the constructor map. -/
private theorem fourierIndexEquiv_right_inv :
    Function.RightInverse
      (fun x : Unit ⊕ (ℕ ⊕ ℕ) ↦
        match x with
        | Sum.inl _ => Mode.constant
        | Sum.inr (Sum.inl n) => Mode.sine n
        | Sum.inr (Sum.inr n) => Mode.cosine n)
      (fun i : Mode ↦
        match i with
        | .constant => Sum.inl ()
        | .sine n => Sum.inr (Sum.inl n)
        | .cosine n => Sum.inr (Sum.inr n)) := by
  -- The coding map is likewise definitionally compatible with the three constructors.
  intro i
  cases i with
  | inl u =>
      cases u
      rfl
  | inr v =>
      cases v <;> rfl

/-- An explicit equivalence between the trigonometric indices and a
three-way disjoint union. -/
def modeEquivSum : Mode ≃ Unit ⊕ (ℕ ⊕ ℕ) where
  toFun i :=
    match i with
    | .constant => Sum.inl ()
    | .sine n => Sum.inr (Sum.inl n)
    | .cosine n => Sum.inr (Sum.inr n)
  invFun x :=
    match x with
    | Sum.inl _ => Mode.constant
    | Sum.inr (Sum.inl n) => Mode.sine n
    | Sum.inr (Sum.inr n) => Mode.cosine n
  left_inv := by exact fourierIndexEquiv_left_inv
  right_inv := by exact fourierIndexEquiv_right_inv

/-- Restrict the cosine coefficients to positive frequencies. -/
private theorem positiveCosineCoefficients_memℓp (coeffs : Coefficients) :
    Memℓp (fun n : ℕ+ ↦ coeffs.2 n) 2 := by
  -- Positive cosine coefficients form a subseries of the square-summable cosine sequence.
  have hcos :
      Summable (fun n : ℕ ↦ ‖coeffs.2 n‖ ^ (2 : ℝ)) := by
    exact (lp.memℓp coeffs.2).summable (by norm_num)
  have hpos :
      Summable (fun n : ℕ+ ↦ ‖coeffs.2 n‖ ^ (2 : ℝ)) := by
    exact hcos.comp_injective (fun m n h ↦ PNat.coe_injective h)
  exact memℓp_gen hpos

/-- The positive cosine coefficients as an `ℓ²` sequence on `ℕ+`. -/
private def positiveCosineCoefficients (coeffs : Coefficients) : ℓ²(ℕ+, ℝ) :=
  ⟨fun n ↦ coeffs.2 n, positiveCosineCoefficients_memℓp coeffs⟩

/-- Reindex a positive-frequency `ℓ²` family by `ℕ`. -/
private theorem positiveFrequencyCoefficientsOnNat_memℓp (coeffs : ℓ²(ℕ+, ℝ)) :
    Memℓp (fun n : ℕ ↦ coeffs (Equiv.pnatEquivNat.symm n)) 2 := by
  -- The equivalence `ℕ ≃ ℕ+` preserves square summability of the positive-frequency branch.
  have hcoeff :
      Summable (fun n : ℕ+ ↦ ‖coeffs n‖ ^ (2 : ℝ)) := by
    exact (lp.memℓp coeffs).summable (by norm_num)
  exact memℓp_gen (by
    exact hcoeff.comp_injective pnatEquivNat.symm.injective)

/-- View a positive-frequency `ℓ²` family as an `ℓ²` family on `ℕ`. -/
private def positiveFrequencyCoefficientsOnNat (coeffs : ℓ²(ℕ+, ℝ)) : ℓ²(ℕ, ℝ) :=
  ⟨fun n ↦ coeffs (Equiv.pnatEquivNat.symm n), positiveFrequencyCoefficientsOnNat_memℓp coeffs⟩

-- Proof sketch: reindex the positive-frequency branches by `ℕ`, use orthogonality of the sine and
-- cosine branches separately, and then transfer the resulting summability statement back to `ℕ+`.
/-- The positive-frequency part of the Fourier series defining `h_{a,b}` is summable
in `L²([0,1], λ)`. -/
theorem summand_summable (coeffs : Coefficients) :
    Summable (summand coeffs) := by
  -- The two orthonormal branches each give a summable series.
  let sineCoeffs : ℓ²(ℕ, ℝ) := positiveFrequencyCoefficientsOnNat coeffs.1
  let cosineCoeffs : ℓ²(ℕ, ℝ) := positiveFrequencyCoefficientsOnNat
    (positiveCosineCoefficients coeffs)
  -- Each orthonormal branch gives a summable synthesis series in `L²([0,1], λ)`.
  have hsine :
      Summable (fun n : ℕ ↦ sineCoeffs n • sine (n + 1)) := by
    simpa [sineCoeffs, positiveFrequencyCoefficientsOnNat,
      LinearIsometry.toSpanSingleton_apply] using
      sine_succ_orthonormal.orthogonalFamily.summable_of_lp sineCoeffs
  have hcosine :
      Summable (fun n : ℕ ↦ cosineCoeffs n • cosine (n + 1)) := by
    simpa [cosineCoeffs, positiveFrequencyCoefficientsOnNat, positiveCosineCoefficients,
      LinearIsometry.toSpanSingleton_apply] using
      cosine_succ_orthonormal.orthogonalFamily.summable_of_lp cosineCoeffs
  have hnat :
      Summable (fun n : ℕ ↦
        sineCoeffs n • sine (n + 1) + cosineCoeffs n • cosine (n + 1)) :=
    hsine.add hcosine
  have hreindexed :
      Summable (summand coeffs ∘ pnatEquivNat.symm) := by
    -- The reindexed summand is exactly the nat-indexed sum of the two orthogonal branches.
    exact hnat
  -- The map `ℕ ≃ ℕ+` has full range, so summability transfers back to the original indexing.
  exact (pnatEquivNat.symm.summable_iff).1 hreindexed

/-- For every square-summable coefficient vector `coeffs = (a, b)`, the full
Fourier series defining `h_{a,b}` converges in `L²([0,1], λ)`. Equivalently, the nat-indexed
series with zeroth term `b 0 • constant` and later terms given by the positive-frequency
summands in order has sum `synthesis coeffs`. -/
theorem hasSum_synthesis (coeffs : Coefficients) :
    HasSum
      (fun n : ℕ ↦
        match n with
        | 0 => coeffs.2 0 • constant
        | n + 1 => summand coeffs (Equiv.pnatEquivNat.symm n))
      (synthesis coeffs) := by
  let terms : ℕ → L2
    | 0 => coeffs.2 0 • constant
    | n + 1 => summand coeffs (Equiv.pnatEquivNat.symm n)
  change HasSum terms (synthesis coeffs)
  have htail : HasSum (summand coeffs ∘ pnatEquivNat.symm)
      (∑' n : ℕ+, summand coeffs n) :=
    (pnatEquivNat.symm.hasSum_iff (f := summand coeffs)).2 (summand_summable coeffs).hasSum
  have hshift : HasSum (fun n : ℕ ↦ terms (n + 1)) (∑' n : ℕ+, summand coeffs n) := htail
  have hfull := (hasSum_nat_add_iff (f := terms) 1).1 hshift
  rw [synthesis, add_comm]
  simpa only [Finset.sum_range_one] using hfull

/-- Identify the cosine-side index set `Unit ⊕ ℕ` with `ℕ` by sending
the constant mode to `0` and the positive cosine modes to `n + 1`. -/
private def constantCosineIndexEquiv : ℕ ≃ Unit ⊕ ℕ where
  toFun
    | 0 => Sum.inl ()
    | n + 1 => Sum.inr n
  invFun
    | Sum.inl _ => 0
    | Sum.inr n => n + 1
  left_inv n := by
    cases n <;> rfl
  right_inv x := by
    cases x with
    | inl u =>
        cases u
        rfl
    | inr n =>
        rfl

/-- The positive-frequency sine branch defines a summable `L²` series
on `ℕ+`. -/
theorem fourierSineSeries_summable (coeffs : Coefficients) :
    Summable (fun n : ℕ+ ↦ coeffs.1 n • sine n) := by
  let sineCoeffs : ℓ²(ℕ, ℝ) := positiveFrequencyCoefficientsOnNat coeffs.1
  -- Reindex the positive-frequency sine coefficients to `ℕ` and use orthogonality there once.
  have hsineNat :
      Summable (fun n : ℕ ↦ sineCoeffs n • sine (n + 1)) := by
    simpa [sineCoeffs, positiveFrequencyCoefficientsOnNat,
      LinearIsometry.toSpanSingleton_apply] using
      sine_succ_orthonormal.orthogonalFamily.summable_of_lp sineCoeffs
  -- Transport the nat-indexed series back to the original positive-frequency indexing.
  exact (pnatEquivNat.symm.summable_iff).1 <| by
    exact hsineNat

/-- The positive-frequency cosine branch defines a summable `L²` series
on `ℕ+`. -/
theorem fourierCosineSeries_summable (coeffs : Coefficients) :
    Summable (fun n : ℕ+ ↦ coeffs.2 n • cosine n) := by
  let cosineCoeffs : ℓ²(ℕ, ℝ) :=
    positiveFrequencyCoefficientsOnNat (positiveCosineCoefficients coeffs)
  -- Reindex the positive cosine branch to `ℕ` and use orthogonality on that branch.
  have hcosineNat :
      Summable (fun n : ℕ ↦ cosineCoeffs n • cosine (n + 1)) := by
    simpa [cosineCoeffs, positiveFrequencyCoefficientsOnNat, positiveCosineCoefficients,
      LinearIsometry.toSpanSingleton_apply] using
      cosine_succ_orthonormal.orthogonalFamily.summable_of_lp cosineCoeffs
  -- Transport the nat-indexed cosine series back to the original positive-frequency indexing.
  exact (pnatEquivNat.symm.summable_iff).1 <| by
    exact hcosineNat

/-- The positive-frequency sine branch has the expected nat-indexed
reindexed sum. -/
private theorem hasSum_fourierSineSeriesOnNat (coeffs : Coefficients) :
    HasSum (fun n : ℕ ↦ coeffs.1 (Equiv.pnatEquivNat.symm n) • sine (n + 1))
      (∑' n : ℕ+, coeffs.1 n • sine n) := by
  -- Reindex the already summable positive-frequency sine series through `ℕ ≃ ℕ+`.
  exact (pnatEquivNat.symm.hasSum_iff).2 (fourierSineSeries_summable coeffs).hasSum

/-- The positive-frequency cosine branch has the expected nat-indexed
reindexed sum. -/
private theorem hasSum_fourierCosineSeriesOnNat (coeffs : Coefficients) :
    HasSum (fun n : ℕ ↦ coeffs.2 (n + 1) • cosine (n + 1))
      (∑' n : ℕ+, coeffs.2 n • cosine n) := by
  -- Reindex the already summable positive-frequency cosine series through `ℕ ≃ ℕ+`.
  exact (pnatEquivNat.symm.hasSum_iff).2 (fourierCosineSeries_summable coeffs).hasSum

/-- The constant, sine and cosine coefficients indexed by `Unit ⊕ (ℕ ⊕ ℕ)`. -/
private def coefficientSumFamily (coeffs : Coefficients) : Unit ⊕ (ℕ ⊕ ℕ) → ℝ
  | Sum.inl _ => coeffs.2 0
  | Sum.inr (Sum.inl n) => coeffs.1 (Equiv.pnatEquivNat.symm n)
  | Sum.inr (Sum.inr n) => coeffs.2 (n + 1)

/-- The branchwise synthesis term corresponding to the explicit
sum-type coefficient family. -/
private def coefficientSynthesisFamily (coeffs : Coefficients) : Unit ⊕ (ℕ ⊕ ℕ) → L2
  | Sum.inl _ => coeffs.2 0 • constant
  | Sum.inr (Sum.inl n) => coeffs.1 (Equiv.pnatEquivNat.symm n) • sine (n + 1)
  | Sum.inr (Sum.inr n) => coeffs.2 (n + 1) • cosine (n + 1)

/-- The explicit branch family of Fourier coefficients is
square-summable on `Unit ⊕ (ℕ ⊕ ℕ)`. -/
private lemma fourierCoefficientSumFamily_memℓp (coeffs : Coefficients) :
    Memℓp (coefficientSumFamily coeffs) 2 := by
  have hconst :
      Summable (fun u : Unit ↦ ‖coefficientSumFamily coeffs (Sum.inl u)‖ ^ (2 : ℝ)) := by
    -- The constant branch is a one-point summable family.
    simpa [coefficientSumFamily] using
      (hasSum_fintype (fun u : Unit ↦ ‖coefficientSumFamily coeffs (Sum.inl u)‖ ^ (2 : ℝ))).summable
  have hsine :
      Summable (fun n : ℕ ↦ ‖coefficientSumFamily coeffs (Sum.inr (Sum.inl n))‖ ^ (2 : ℝ)) := by
    -- The sine branch is exactly the reindexed positive-frequency `ℓ²` sequence.
    exact (positiveFrequencyCoefficientsOnNat_memℓp coeffs.1).summable (by norm_num)
  have hcos :
      Summable (fun n : ℕ ↦ ‖coefficientSumFamily coeffs (Sum.inr (Sum.inr n))‖ ^ (2 : ℝ)) := by
    -- The cosine branch is the nat-indexed version of the positive cosine coefficients.
    exact
      (positiveFrequencyCoefficientsOnNat_memℓp (positiveCosineCoefficients coeffs)).summable
        (by norm_num)
  have hright :
      Summable
        (fun i : ℕ ⊕ ℕ ↦ ‖coefficientSumFamily coeffs (Sum.inr i)‖ ^ (2 : ℝ)) := by
    -- Combine the sine and cosine branches on the right-hand sum.
    exact Summable.sum _ hsine hcos
  have hsum :
      Summable (fun i : Unit ⊕ (ℕ ⊕ ℕ) ↦ ‖coefficientSumFamily coeffs i‖ ^ (2 : ℝ)) := by
    -- Then add the constant branch back in.
    exact Summable.sum _ hconst hright
  exact memℓp_gen hsum

/-- The packaged coefficient family is square-summable on the
trigonometric Hilbert-basis index type. -/
private theorem fourierCoefficientFamily_memℓp (coeffs : Coefficients) :
    Memℓp
      (fun i : Mode ↦
        match i with
        | .constant => coeffs.2 0
        | .sine n => coeffs.1 (Equiv.pnatEquivNat.symm n)
        | .cosine n => coeffs.2 (n + 1))
      2 := by
  -- Transport the square-summable branch family through the explicit index equivalence once.
  have hsum :
      Summable (fun i : Unit ⊕ (ℕ ⊕ ℕ) ↦ ‖coefficientSumFamily coeffs i‖ ^ (2 : ℝ)) := by
    exact (fourierCoefficientSumFamily_memℓp coeffs).summable (by norm_num)
  refine memℓp_gen ?_
  have hrewrite :
      (fun i : Mode ↦
        ‖match i with
          | .constant => coeffs.2 0
          | .sine n => coeffs.1 (Equiv.pnatEquivNat.symm n)
          | .cosine n => coeffs.2 (n + 1)‖ ^ ENNReal.toReal 2) =
        fun i : Mode ↦
          ‖coefficientSumFamily coeffs (modeEquivSum i)‖ ^ ENNReal.toReal 2 := by
    funext i
    cases i <;> rfl
  rw [hrewrite]
  exact (modeEquivSum.summable_iff).2 hsum

/-- Package the real Fourier coefficients into one
`ℓ²` coordinate family on the trigonometric Hilbert-basis index type. -/
def toCoordinates (coeffs : Coefficients) : ℓ²(Mode, ℝ) :=
  ⟨fun i ↦
      match i with
      | .constant => coeffs.2 0
      | .sine n => coeffs.1 (Equiv.pnatEquivNat.symm n)
      | .cosine n => coeffs.2 (n + 1),
    by exact fourierCoefficientFamily_memℓp coeffs⟩

/-- The constant basis coordinate is the zeroth cosine coefficient. -/
@[simp] theorem toCoordinates_constant (coeffs : Coefficients) :
    toCoordinates coeffs Mode.constant = coeffs.2 0 :=
  rfl

/-- The sine basis coordinate at frequency `n + 1` is the corresponding positive sine coefficient. -/
@[simp] theorem toCoordinates_sine (coeffs : Coefficients) (n : ℕ) :
    toCoordinates coeffs (Mode.sine n) =
      coeffs.1 (Equiv.pnatEquivNat.symm n) :=
  rfl

/-- The cosine basis coordinate at frequency `n + 1` is the corresponding cosine coefficient. -/
@[simp] theorem toCoordinates_cosine (coeffs : Coefficients) (n : ℕ) :
    toCoordinates coeffs (Mode.cosine n) = coeffs.2 (n + 1) :=
  rfl

/-- The constant branch of `coefficientSynthesisFamily` has the expected
one-point sum. -/
private lemma coefficientSynthesisFamily_constant_hasSum (coeffs : Coefficients) :
    HasSum (fun u : Unit ↦ coefficientSynthesisFamily coeffs (Sum.inl u))
      (coeffs.2 0 • constant) := by
  -- The constant branch is indexed by the one-point type `Unit`.
  simpa [coefficientSynthesisFamily] using
    (hasSum_fintype (fun u : Unit ↦ coefficientSynthesisFamily coeffs (Sum.inl u)))

/-- The sine branch of `coefficientSynthesisFamily` is the nat-indexed
positive-frequency sine series. -/
private lemma coefficientSynthesisFamily_sine_hasSum (coeffs : Coefficients) :
    HasSum (fun n : ℕ ↦ coefficientSynthesisFamily coeffs (Sum.inr (Sum.inl n)))
      (∑' n : ℕ+, coeffs.1 n • sine n) := by
  -- This is exactly the previously established nat reindexing of the sine series.
  simpa [coefficientSynthesisFamily] using hasSum_fourierSineSeriesOnNat coeffs

/-- The cosine branch of `coefficientSynthesisFamily` is the nat-indexed
positive-frequency cosine series. -/
private lemma coefficientSynthesisFamily_cosine_hasSum (coeffs : Coefficients) :
    HasSum (fun n : ℕ ↦ coefficientSynthesisFamily coeffs (Sum.inr (Sum.inr n)))
      (∑' n : ℕ+, coeffs.2 n • cosine n) := by
  -- This is exactly the previously established nat reindexing of the cosine series.
  simpa [coefficientSynthesisFamily] using hasSum_fourierCosineSeriesOnNat coeffs

/-- Combining the sine and cosine branches gives the right-hand
two-branch sum on `ℕ ⊕ ℕ`. -/
private lemma coefficientSynthesisFamily_right_hasSum (coeffs : Coefficients) :
    HasSum (fun i : ℕ ⊕ ℕ ↦ coefficientSynthesisFamily coeffs (Sum.inr i))
      ((∑' n : ℕ+, coeffs.1 n • sine n) + ∑' n : ℕ+, coeffs.2 n • cosine n) := by
  -- Assemble the two positive-frequency branches before adding back the constant mode.
  exact (coefficientSynthesisFamily_sine_hasSum coeffs).sum
    (coefficientSynthesisFamily_cosine_hasSum coeffs)

/-- The packaged coefficient family synthesizes back to the
real Fourier series. -/
private lemma hasSum_coefficientSynthesisFamily (coeffs : Coefficients) :
    HasSum (coefficientSynthesisFamily coeffs)
      (coeffs.2 0 • constant +
        ((∑' n : ℕ+, coeffs.1 n • sine n) + ∑' n : ℕ+, coeffs.2 n • cosine n)) := by
  -- Add the one-point constant branch to the already packaged sine/cosine branch sum.
  exact (coefficientSynthesisFamily_constant_hasSum coeffs).sum
    (coefficientSynthesisFamily_right_hasSum coeffs)

/-- The normalized basis expansion of the packed coefficients sums to their explicit Fourier synthesis. -/
theorem hasSum_toCoordinates (coeffs : Coefficients) :
    HasSum
      (fun i : Mode ↦
        toCoordinates coeffs i • normalizedSystem i)
      (synthesis coeffs) := by
  -- Keep the synthesis proof in explicit constant/sine/cosine branch form until the final transport.
  have hsineSummable : Summable (fun n : ℕ+ ↦ coeffs.1 n • sine n) :=
    fourierSineSeries_summable coeffs
  have hcosSummable : Summable (fun n : ℕ+ ↦ coeffs.2 n • cosine n) :=
    fourierCosineSeries_summable coeffs
  have hbranch :
      HasSum (coefficientSynthesisFamily coeffs) (synthesis coeffs) := by
    have hpack := hasSum_coefficientSynthesisFamily coeffs
    have htarget :
        coeffs.2 0 • constant +
            ((∑' n : ℕ+, coeffs.1 n • sine n) + ∑' n : ℕ+, coeffs.2 n • cosine n) =
          synthesis coeffs := by
      rw [synthesis]
      congr 1
      change
        (∑' n : ℕ+, coeffs.1 n • sine n) + ∑' n : ℕ+, coeffs.2 n • cosine n =
          ∑' n : ℕ+, (coeffs.1 n • sine n + coeffs.2 n • cosine n)
      exact (Summable.tsum_add hsineSummable hcosSummable).symm
    exact htarget ▸ hpack
  have htransport :
      HasSum
        (fun i : Mode ↦ coefficientSynthesisFamily coeffs (modeEquivSum i))
        (synthesis coeffs) := by
    exact (modeEquivSum.hasSum_iff).2 hbranch
  have hfamily :
      (fun i : Mode ↦ coefficientSynthesisFamily coeffs (modeEquivSum i)) =
        (fun i : Mode ↦
          toCoordinates coeffs i • normalizedSystem i) := by
    funext i
    cases i <;> rfl
  rw [← hfamily]
  exact htransport

/-- Rewrite the Fourier series as Hilbert-basis
synthesis of the packaged coordinate family. -/
theorem synthesis_eq_basis_repr_symm (coeffs : Coefficients) :
    synthesis coeffs = basis.repr.symm (toCoordinates coeffs) := by
  -- The Hilbert-basis synthesis of a coordinate family is uniquely determined by its sum.
  have hsynth :
      HasSum
        (fun i : Mode ↦
          toCoordinates coeffs i • basis i)
        (synthesis coeffs) := by
    simpa [coe_basis] using hasSum_toCoordinates coeffs
  exact
    ((HilbertBasis.hasSum_repr_symm basis (toCoordinates coeffs)).unique
      hsynth).symm

/-- The sine branch of an `ℓ²` family on the trigonometric indices is
square-summable when reindexed by positive frequencies. -/
private theorem sineCoordinateFamily_memℓp (coords : ℓ²(Mode, ℝ)) :
    Memℓp (fun n : ℕ+ ↦ coords (.sine (Equiv.pnatEquivNat n))) 2 := by
  let sineEmbedding : ℕ+ → Mode := fun n ↦ .sine (Equiv.pnatEquivNat n)
  -- Restrict the ambient `ℓ²` family to the injective sine branch.
  have hcoords : Summable (fun i : Mode ↦ ‖coords i‖ ^ (2 : ℝ)) := by
    exact (lp.memℓp coords).summable (by norm_num)
  have hsine :
      Summable (fun n : ℕ+ ↦ ‖coords (sineEmbedding n)‖ ^ (2 : ℝ)) := by
    exact hcoords.comp_injective (fun m n h ↦ by simpa [sineEmbedding] using h)
  change Memℓp (fun n : ℕ+ ↦ coords (sineEmbedding n)) 2
  exact memℓp_gen hsine

/-- The constant mode together with the positive cosine branch forms a
square-summable cosine coefficient sequence on `ℕ`. -/
private theorem constantCosineCoordinateFamily_memℓp (coords : ℓ²(Mode, ℝ)) :
    Memℓp
      (fun n : ℕ ↦
        match n with
        | 0 => coords .constant
        | n + 1 => coords (.cosine n))
      2 := by
  let constantCosineEmbedding : ℕ → Mode
    | 0 => .constant
    | n + 1 => .cosine n
  -- Restrict the ambient `ℓ²` family to the injective constant-plus-cosine branch.
  have hcoords : Summable (fun i : Mode ↦ ‖coords i‖ ^ (2 : ℝ)) := by
    exact (lp.memℓp coords).summable (by norm_num)
  have hbranch :
      Summable (fun n : ℕ ↦ ‖coords (constantCosineEmbedding n)‖ ^ (2 : ℝ)) := by
    exact hcoords.comp_injective <| by
      intro m n h
      cases m <;> cases n <;> cases h <;> rfl
  have hfun :
      (fun n : ℕ ↦ coords (constantCosineEmbedding n)) =
        fun n : ℕ ↦
          match n with
          | 0 => coords .constant
          | n + 1 => coords (.cosine n) := by
    funext n
    cases n <;> rfl
  rw [← hfun]
  exact memℓp_gen hbranch

/-- Recover the real Fourier coefficients of an
`L²([0,1], λ)` function from the coordinates of the real Fourier Hilbert basis. -/
def coefficientsOf (f : L2) : Coefficients :=
  (⟨fun n ↦ basis.repr f (.sine (Equiv.pnatEquivNat n)),
      by exact sineCoordinateFamily_memℓp (basis.repr f)⟩,
    ⟨fun n ↦
        match n with
        | 0 => basis.repr f .constant
        | n + 1 => basis.repr f (.cosine n),
      by exact constantCosineCoordinateFamily_memℓp (basis.repr f)⟩)

/-- The packaged coordinate family of `coefficientsOf f` is exactly the
Hilbert-basis coordinate family of `f`. -/
theorem toCoordinates_coefficientsOf (f : L2) :
    toCoordinates (coefficientsOf f) = basis.repr f := by
  -- Each branch of the packaged source coefficients matches the corresponding Hilbert-basis branch.
  ext i
  cases i <;> simp [coefficientsOf, toCoordinates]

/-- Synthesizing the recovered coefficient vector reproduces the
original `L²` function. -/
theorem synthesis_coefficientsOf (f : L2) :
    synthesis (coefficientsOf f) = f := by
  -- Once the coefficient family agrees with the Hilbert-basis coordinates, synthesis is immediate.
  calc
    synthesis (coefficientsOf f)
        = basis.repr.symm (toCoordinates (coefficientsOf f)) := by
            exact synthesis_eq_basis_repr_symm (coefficientsOf f)
    _ = basis.repr.symm (basis.repr f) := by
          rw [toCoordinates_coefficientsOf]
    _ = f := by
          simp

-- Proof sketch: first show existence of a Fourier expansion by density of step functions, then
-- prove uniqueness from orthogonality of the trigonometric system. Equivalently,
-- this is the coefficient statement obtained from the canonical Hilbert basis
-- `basis`, with sine coefficients indexed by `ℕ+`.
/-- Every real `L²` function on `[0,1]` has a unique Fourier expansion with
square-summable sine coefficients `a : ℓ²(ℕ+, ℝ)` and cosine coefficients `b : ℓ²(ℕ, ℝ)`, where
`b 0` is the coefficient of the normalized constant mode `1` (equivalently,
`(b 0 / Real.sqrt 2)` is the coefficient of `C₀`). -/
theorem existsUnique_synthesis (f : L2) :
    ∃! coeffs : Coefficients, synthesis coeffs = f := by
  refine ⟨coefficientsOf f, synthesis_coefficientsOf f, ?_⟩
  intro coeffs hcoeffs
  -- Apply the Hilbert-basis coordinate map once; the packaged coefficient family is then forced.
  have hfamily :
      toCoordinates coeffs = basis.repr f := by
    simpa [synthesis_eq_basis_repr_symm] using congrArg basis.repr hcoeffs
  have hfamily' :
      toCoordinates coeffs = toCoordinates (coefficientsOf f) := by
    rw [hfamily, toCoordinates_coefficientsOf]
  -- Compare the sine branch and the two cosine branches to recover the source coefficient pair.
  apply Prod.ext
  · ext n
    have hbranch :=
      congrArg
        (fun g : ℓ²(Mode, ℝ) ↦
          g (Mode.sine (Equiv.pnatEquivNat n)))
        hfamily'
    simpa [toCoordinates] using hbranch
  · ext n
    cases n with
    | zero =>
        have hbranch :=
          congrArg
            (fun g : ℓ²(Mode, ℝ) ↦
              g Mode.constant)
            hfamily'
        simpa [toCoordinates] using hbranch
    | succ n =>
        have hbranch :=
          congrArg
            (fun g : ℓ²(Mode, ℝ) ↦
              g (Mode.cosine n))
            hfamily'
        simpa [toCoordinates] using hbranch

/-- The linear Fourier-synthesis map from square-summable real coefficients to `L²([0,1], λ)`. -/
def synthesisLinearMap : Coefficients →ₗ[ℝ] L2 where
  toFun := synthesis
  map_add' := by
    intro coeffs₁ coeffs₂
    -- Add the two convergent series term by term.
    have hsum₁ : Summable (summand coeffs₁) := summand_summable coeffs₁
    have hsum₂ : Summable (summand coeffs₂) := summand_summable coeffs₂
    calc
      synthesis (coeffs₁ + coeffs₂)
          = ((coeffs₁ + coeffs₂).2 0) • constant
              + ∑' n : ℕ+, (summand coeffs₁ n + summand coeffs₂ n) := by
                  simp [synthesis, summand_add]
      _ = (coeffs₁.2 0 + coeffs₂.2 0) • constant
            + ∑' n : ℕ+, (summand coeffs₁ n + summand coeffs₂ n) := by
              rfl
      _ = (coeffs₁.2 0 • constant + ∑' n : ℕ+, summand coeffs₁ n) +
            (coeffs₂.2 0 • constant + ∑' n : ℕ+, summand coeffs₂ n) := by
              rw [Summable.tsum_add hsum₁ hsum₂]
              rw [add_smul]
              abel_nf
      _ = synthesis coeffs₁ + synthesis coeffs₂ := by
            simp [synthesis]
  map_smul' := by
    intro c coeffs
    -- After isolating homogeneity of each summand, `tsum_smul` finishes the synthesis-map proof.
    have hsum : Summable (summand coeffs) := summand_summable coeffs
    calc
      synthesis (c • coeffs)
          = (c * coeffs.2 0) • constant + ∑' n : ℕ+, c • summand coeffs n := by
              simp [synthesis, summand_smul, Pi.smul_apply]
      _ = c • (coeffs.2 0 • constant + ∑' n : ℕ+, summand coeffs n) := by
            rw [hsum.tsum_const_smul c]
            simp [smul_add, smul_smul]
      _ = c • synthesis coeffs := by
            simp [synthesis]

/-- The space `seriesSubmodule` of real Fourier series on `[0,1]`. -/
def seriesSubmodule : Submodule ℝ L2 :=
  LinearMap.range synthesisLinearMap

/-- Every real Fourier series belongs to the space `seriesSubmodule`. -/
theorem synthesis_mem_seriesSubmodule (coeffs : Coefficients) :
    synthesis coeffs ∈ seriesSubmodule :=
  LinearMap.mem_range_self synthesisLinearMap coeffs

/-- The Fourier-series subspace `seriesSubmodule` exhausts `L²([0,1], λ)`. -/
theorem seriesSubmodule_eq_top : seriesSubmodule = ⊤ := by
  -- Every `L²` function has a Fourier expansion, so the synthesis-map range is all of `L²`.
  rw [Submodule.eq_top_iff']
  intro f
  rcases existsUnique_synthesis f with ⟨coeffs, hcoeffs, _⟩
  exact ⟨coeffs, hcoeffs⟩

/-- The vector space `seriesSubmodule` of Fourier series is a closed linear subspace of
`L²([0,1], λ)`. -/
theorem isClosed_seriesSubmodule : IsClosed (seriesSubmodule : Set L2) := by
  simp [seriesSubmodule_eq_top]

/-- The constant branch of the coefficient norm-square family sums to
`b 0 ^ 2`. -/
private lemma coefficientSumFamily_constant_normSq_hasSum (coeffs : Coefficients) :
    HasSum (fun u : Unit ↦ ‖coefficientSumFamily coeffs (Sum.inl u)‖ ^ (2 : ℝ))
      (coeffs.2 0 ^ 2) := by
  -- The constant branch is a one-point family, and `‖x‖ ^ 2 = x ^ 2` over `ℝ`.
  simpa [coefficientSumFamily, Real.norm_eq_abs, sq_abs] using
    (hasSum_fintype (fun u : Unit ↦ ‖coefficientSumFamily coeffs (Sum.inl u)‖ ^ (2 : ℝ)))

/-- The sine branch of the coefficient norm-square family is the
nat-indexed reindexing of the positive-frequency sine squares. -/
private lemma coefficientSumFamily_sine_normSq_hasSum (coeffs : Coefficients) :
    HasSum (fun n : ℕ ↦ ‖coefficientSumFamily coeffs (Sum.inr (Sum.inl n))‖ ^ (2 : ℝ))
      (∑' n : ℕ+, coeffs.1 n ^ 2) := by
  -- Transport the square-summable sine coefficients through `ℕ ≃ ℕ+` once.
  simpa [Function.comp, coefficientSumFamily, Real.norm_eq_abs, sq_abs] using!
    (pnatEquivNat.symm.hasSum_iff).2 (((lp.memℓp coeffs.1).summable (by norm_num)).hasSum)

/-- The cosine branch of the coefficient norm-square family is the
nat-indexed reindexing of the positive-frequency cosine squares. -/
private lemma coefficientSumFamily_cosine_normSq_hasSum (coeffs : Coefficients) :
    HasSum (fun n : ℕ ↦ ‖coefficientSumFamily coeffs (Sum.inr (Sum.inr n))‖ ^ (2 : ℝ))
      (∑' n : ℕ+, coeffs.2 n ^ 2) := by
  -- Use the already packaged positive cosine coefficient family on `ℕ+`.
  simpa [Function.comp, coefficientSumFamily, Real.norm_eq_abs, sq_abs] using!
    (pnatEquivNat.symm.hasSum_iff).2
      (((positiveCosineCoefficients_memℓp coeffs).summable (by norm_num)).hasSum)

/-- Combining the sine and cosine coefficient norm-square branches gives
the full right-hand branch on `ℕ ⊕ ℕ`. -/
private lemma coefficientSumFamily_right_normSq_hasSum (coeffs : Coefficients) :
    HasSum (fun i : ℕ ⊕ ℕ ↦ ‖coefficientSumFamily coeffs (Sum.inr i)‖ ^ (2 : ℝ))
      ((∑' n : ℕ+, coeffs.1 n ^ 2) + ∑' n : ℕ+, coeffs.2 n ^ 2) := by
  -- Assemble the two positive-frequency scalar branches before adding the constant term.
  exact (coefficientSumFamily_sine_normSq_hasSum coeffs).sum
    (coefficientSumFamily_cosine_normSq_hasSum coeffs)

-- Proof sketch: expand `f` in the orthogonal trigonometric system, apply the Pythagorean theorem
-- in the Hilbert space `L²([0,1], λ)`, and identify the squared norm of the coefficient vector.
/-- Compute the squared `ℓ²` norm of the packaged coefficient family. -/
theorem norm_toCoordinates_sq (coeffs : Coefficients) :
    ‖toCoordinates coeffs‖ ^ 2 =
      coeffs.2 0 ^ 2 + ∑' n : ℕ+, (coeffs.1 n ^ 2 + coeffs.2 n ^ 2) := by
  -- keep the square-sum in the explicit branch family until the final
  -- `modeEquivSum` transport, then combine the positive-frequency branches once.
  have hbranch :
      HasSum (fun i : Unit ⊕ (ℕ ⊕ ℕ) ↦ ‖coefficientSumFamily coeffs i‖ ^ (2 : ℝ))
        (coeffs.2 0 ^ 2 + ((∑' n : ℕ+, coeffs.1 n ^ 2) + ∑' n : ℕ+, coeffs.2 n ^ 2)) := by
    exact (coefficientSumFamily_constant_normSq_hasSum coeffs).sum
      (coefficientSumFamily_right_normSq_hasSum coeffs)
  have htransport :
      HasSum
        (fun i : Mode ↦ ‖coefficientSumFamily coeffs (modeEquivSum i)‖ ^ (2 : ℝ))
        (coeffs.2 0 ^ 2 + ((∑' n : ℕ+, coeffs.1 n ^ 2) + ∑' n : ℕ+, coeffs.2 n ^ 2)) := by
    exact (modeEquivSum.hasSum_iff).2 hbranch
  have hfamily :
      (fun i : Mode ↦ ‖coefficientSumFamily coeffs (modeEquivSum i)‖ ^ (2 : ℝ)) =
        (fun i : Mode ↦ ‖toCoordinates coeffs i‖ ^ (2 : ℝ)) := by
    funext i
    cases i <;> rfl
  have hsine :
      Summable (fun n : ℕ+ ↦ coeffs.1 n ^ 2) := by
    simpa [Real.norm_eq_abs, sq_abs] using ((lp.memℓp coeffs.1).summable (by norm_num))
  have hcos :
      Summable (fun n : ℕ+ ↦ coeffs.2 n ^ 2) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      ((positiveCosineCoefficients_memℓp coeffs).summable (by norm_num))
  calc
    ‖toCoordinates coeffs‖ ^ 2
        = ∑' i : Mode, ‖toCoordinates coeffs i‖ ^ (2 : ℝ) := by
            simpa using
              (lp.hasSum_norm (by norm_num) (toCoordinates coeffs)).tsum_eq.symm
    _ = coeffs.2 0 ^ 2 + ((∑' n : ℕ+, coeffs.1 n ^ 2) + ∑' n : ℕ+, coeffs.2 n ^ 2) := by
          rw [← hfamily]
          exact htransport.tsum_eq
    _ = coeffs.2 0 ^ 2 + ∑' n : ℕ+, (coeffs.1 n ^ 2 + coeffs.2 n ^ 2) := by
          congr 1
          exact (Summable.tsum_add hsine hcos).symm

/-- Parseval's identity for the real Fourier expansion on `[0,1]`. -/
theorem parseval {f : L2} {coeffs : Coefficients}
    (hf : synthesis coeffs = f) :
    ‖f‖ ^ 2 = coeffs.2 0 ^ 2 + ∑' n : ℕ+, (coeffs.1 n ^ 2 + coeffs.2 n ^ 2) := by
  -- Parseval is proved in the Hilbert-basis coordinate family, not from the
  -- product norm on `Coefficients`.
  have hfamily :
      toCoordinates coeffs = basis.repr f := by
    simpa [synthesis_eq_basis_repr_symm] using congrArg basis.repr hf
  have hnorm : ‖basis.repr f‖ = ‖f‖ := by
    exact basis.repr.norm_map f
  calc
    ‖f‖ ^ 2 = ‖basis.repr f‖ ^ 2 := by
      rw [← hnorm]
    _ = ‖toCoordinates coeffs‖ ^ 2 := by
      rw [← hfamily]
    _ = coeffs.2 0 ^ 2 + ∑' n : ℕ+, (coeffs.1 n ^ 2 + coeffs.2 n ^ 2) :=
      norm_toCoordinates_sq coeffs

/-- For every `f ∈ L²([0,1], λ)`, there exists a unique coefficient vector
`coeffs = (a, b)` with `synthesis coeffs = f`, and these coefficients satisfy Parseval's
identity `‖f‖ ^ 2 = b 0 ^ 2 + ∑' n : ℕ+, (a n ^ 2 + b n ^ 2)`. -/
theorem existsUnique_synthesis_parseval (f : L2) :
    ∃! coeffs : Coefficients,
      synthesis coeffs = f ∧
        ‖f‖ ^ 2 = coeffs.2 0 ^ 2 + ∑' n : ℕ+, (coeffs.1 n ^ 2 + coeffs.2 n ^ 2) := by
  rcases existsUnique_synthesis f with ⟨coeffs, hcoeffs, huniq⟩
  refine ⟨coeffs, ?_, ?_⟩
  · -- The previously constructed coefficient vector already satisfies Parseval.
    exact ⟨hcoeffs, parseval hcoeffs⟩
  · intro other hother
    -- Uniqueness comes from the already-established uniqueness of the Fourier synthesis map.
    exact huniq other hother.1

end

end RealFourier

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import ReasLib.MeasureTheory.Measure.BoundedlyFiniteLaw
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import ReasLib.Probability.LaplaceTransform

/-!
# Transforms of laws of random measures

The Laplace transform averages the exponential of the negative integral of a nonnegative
test function. The characteristic functional averages the complex exponential of the
integral of a real test function. Both use compactly supported continuous tests.

On a locally compact Polish Hausdorff space with its Borel structure, either transform
determines the law of a boundedly finite random measure. Agreement on individual tests
gives agreement of the joint laws of every finite family of test integrals.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 24.
-/

public section

noncomputable section

open MeasureTheory
open scoped BigOperators CompactlySupported NNReal

universe u

namespace BoundedlyFiniteMeasure

variable {E : Type u} [PseudoMetricSpace E] [MeasurableSpace E]

/-- The Laplace transform of a probability law on boundedly finite measures, evaluated at a
nonnegative compactly supported continuous test function. -/
@[expose]
def laplaceTransform
    (P : ProbabilityMeasure (BoundedlyFiniteMeasure E))
    (f : C_c(E, ℝ≥0)) : ℝ :=
  ∫ μ, Real.exp (-BoundedlyFiniteMeasure.nonnegativeVagueIntegral f μ)
    ∂(P : Measure (BoundedlyFiniteMeasure E))

-- Proof sketch: unfold `laplaceTransform`; this is exactly the expectation of the
-- test functional `μ ↦ exp (-∫ f dμ)` under the law `P`.
/-- Expanding `laplaceTransform P f` gives the expectation under `P` of the exponential of
the negated nonnegative test integral. -/
theorem laplaceTransform_def
    (P : ProbabilityMeasure (BoundedlyFiniteMeasure E))
    (f : C_c(E, ℝ≥0)) :
    laplaceTransform P f =
      ∫ μ, Real.exp (-BoundedlyFiniteMeasure.nonnegativeVagueIntegral f μ)
        ∂(P : Measure (BoundedlyFiniteMeasure E)) :=
by
  -- Proof comment: this is exactly the defining formula of `laplaceTransform`.
  rfl

/-- The characteristic function of a probability law on boundedly finite measures, evaluated at a
real-valued compactly supported continuous test function. -/
@[expose]
def characteristicFunctional
    (P : ProbabilityMeasure (BoundedlyFiniteMeasure E))
    (f : C_c(E, ℝ)) : ℂ :=
  ∫ μ, Complex.exp ((BoundedlyFiniteMeasure.vagueIntegral f μ : ℂ) * Complex.I)
    ∂(P : Measure (BoundedlyFiniteMeasure E))

-- Proof sketch: unfold `characteristicFunctional`; this is exactly the expectation
-- of the Fourier kernel `μ ↦ exp (i ∫ f dμ)` under the law `P`.
/-- Expanding `characteristicFunctional P f` gives the expectation of the
complex Fourier kernel of the real test integral under `P`. -/
theorem characteristicFunctional_def
    (P : ProbabilityMeasure (BoundedlyFiniteMeasure E))
    (f : C_c(E, ℝ)) :
    characteristicFunctional P f =
      ∫ μ, Complex.exp ((BoundedlyFiniteMeasure.vagueIntegral f μ : ℂ) * Complex.I)
        ∂(P : Measure (BoundedlyFiniteMeasure E)) :=
by
  -- Proof comment: this is exactly the defining formula of
  -- `characteristicFunctional`.
  rfl

section LawExtensionality

variable [BorelSpace E] [LocallyCompactSpace E]

/-- A nonnegative weighted sum of test integrals is the single
nonnegative vague integral of the weighted sum test function. -/
private theorem nonnegativeVagueIntegralWeightedSum
    {n : ℕ} (fs : Fin n → C_c(E, ℝ≥0)) (a : Fin n → ℝ≥0) (μ : BoundedlyFiniteMeasure E) :
    BoundedlyFiniteMeasure.nonnegativeVagueIntegral (∑ i, a i • fs i) μ =
      ∑ i, (a i : ℝ) * BoundedlyFiniteMeasure.nonnegativeVagueIntegral (fs i) μ := by
  -- Proof comment: rewrite the nonnegative integral as an ordinary real-valued vague integral,
  -- then use finite linearity of the Bochner integral.
  rw [nonnegativeVagueIntegral_eq_vagueIntegral_toReal, BoundedlyFiniteMeasure.vagueIntegral_apply]
  calc
    ∫ x, (∑ i, a i • fs i).toReal x ∂(μ : Measure E)
        = ∫ x, ∑ i, (a i : ℝ) * (fs i).toReal x ∂(μ : Measure E) := by
            congr with x
            simp
    _ = ∑ i, ∫ x, (a i : ℝ) * (fs i).toReal x ∂(μ : Measure E) := by
          rw [integral_finsetSum]
          intro i hi
          exact Integrable.const_mul (integrable_vagueTest μ (fs i).toReal) (a i : ℝ)
    _ = ∑ i, (a i : ℝ) * BoundedlyFiniteMeasure.nonnegativeVagueIntegral (fs i) μ := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [integral_const_mul, ← BoundedlyFiniteMeasure.vagueIntegral_apply,
            ← nonnegativeVagueIntegral_eq_vagueIntegral_toReal]

/-- A real weighted sum of nonnegative test integrals is the vague
integral of the corresponding real-valued weighted sum test function. -/
private theorem vagueIntegralWeightedToRealSum
    {n : ℕ} (fs : Fin n → C_c(E, ℝ≥0)) (t : Fin n → ℝ) (μ : BoundedlyFiniteMeasure E) :
    BoundedlyFiniteMeasure.vagueIntegral (∑ i, t i • (fs i).toReal) μ =
      ∑ i, t i * BoundedlyFiniteMeasure.nonnegativeVagueIntegral (fs i) μ := by
  -- Proof comment: expand the vague integral of the finite sum and pull each scalar outside.
  rw [BoundedlyFiniteMeasure.vagueIntegral_apply]
  calc
    ∫ x, (∑ i, t i • (fs i).toReal) x ∂(μ : Measure E)
        = ∫ x, ∑ i, t i * (fs i).toReal x ∂(μ : Measure E) := by
            congr with x
            simp
    _ = ∑ i, ∫ x, t i * (fs i).toReal x ∂(μ : Measure E) := by
          rw [integral_finsetSum]
          intro i hi
          exact Integrable.const_mul (integrable_vagueTest μ (fs i).toReal) (t i)
    _ = ∑ i, t i * BoundedlyFiniteMeasure.nonnegativeVagueIntegral (fs i) μ := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [integral_const_mul, ← BoundedlyFiniteMeasure.vagueIntegral_apply,
            ← nonnegativeVagueIntegral_eq_vagueIntegral_toReal]

/-- The characteristic function of a finite tuple law is the
characteristic function of the corresponding weighted test integral. -/
private theorem tupleLawCharFunDualEqCharacteristicProbe
    {n : ℕ} (fs : Fin n → C_c(E, ℝ≥0))
    (P : ProbabilityMeasure (BoundedlyFiniteMeasure E))
    (L : StrongDual ℝ (Fin n → ℝ)) :
    MeasureTheory.charFunDual
        (Measure.map (BoundedlyFiniteMeasure.integralTuple fs)
          (P : Measure (BoundedlyFiniteMeasure E)))
        L =
      characteristicFunctional P
        (∑ i, (L (Pi.single i (1 : ℝ))) • (fs i).toReal) := by
  have hProbeMeas :
      AEStronglyMeasurable
        (fun v : Fin n → ℝ ↦ Complex.exp ((L v : ℂ) * Complex.I))
        (Measure.map (BoundedlyFiniteMeasure.integralTuple fs)
          (P : Measure (BoundedlyFiniteMeasure E))) := by
    have hMeas :
        Measurable (fun v : Fin n → ℝ ↦ Complex.exp ((L v : ℂ) * Complex.I)) := by
      fun_prop
    exact hMeas.aestronglyMeasurable
  -- Proof comment: push the tuple-law characteristic function back to the original law `P`.
  rw [MeasureTheory.charFunDual_apply,
    integral_map (BoundedlyFiniteMeasure.measurable_integralTuple fs).aemeasurable
      hProbeMeas]
  -- Proof comment: the dual probe decomposes into the finite weighted sum of tuple coordinates.
  congr with μ
  have hsum :
      L (BoundedlyFiniteMeasure.integralTuple fs μ) =
        ∑ i, L (Pi.single i
          (BoundedlyFiniteMeasure.nonnegativeVagueIntegral (fs i) μ)) := by
    have hdecomp :
        ∑ i, (Pi.single i
          (BoundedlyFiniteMeasure.nonnegativeVagueIntegral (fs i) μ) : Fin n → ℝ) =
          BoundedlyFiniteMeasure.integralTuple fs μ := by
      ext j
      simp [BoundedlyFiniteMeasure.integralTuple]
    calc
      L (BoundedlyFiniteMeasure.integralTuple fs μ) = L
          (∑ i, (Pi.single i
            (BoundedlyFiniteMeasure.nonnegativeVagueIntegral (fs i) μ) : Fin n → ℝ)) := by
            rw [← hdecomp]
      _ = ∑ i, L (Pi.single i
            (BoundedlyFiniteMeasure.nonnegativeVagueIntegral (fs i) μ)) := by
            rw [map_sum]
  have hsingle :
      ∀ i : Fin n,
        L (Pi.single i (BoundedlyFiniteMeasure.nonnegativeVagueIntegral (fs i) μ)) =
          L (Pi.single i (1 : ℝ)) *
            BoundedlyFiniteMeasure.nonnegativeVagueIntegral (fs i) μ := by
    intro i
    calc
      L (Pi.single i (BoundedlyFiniteMeasure.nonnegativeVagueIntegral (fs i) μ))
          = L
              ((BoundedlyFiniteMeasure.nonnegativeVagueIntegral (fs i) μ) •
                (Pi.single i (1 : ℝ) : Fin n → ℝ)) := by
                  congr
                  ext j
                  by_cases hij : j = i
                  · subst hij
                    simp
                  · simp [hij]
      _ = (BoundedlyFiniteMeasure.nonnegativeVagueIntegral (fs i) μ) • L (Pi.single i (1 : ℝ)) := by
            rw [map_smul]
      _ = L (Pi.single i (1 : ℝ)) *
            BoundedlyFiniteMeasure.nonnegativeVagueIntegral (fs i) μ := by
            rw [smul_eq_mul, mul_comm]
  -- Proof comment: identify the resulting real exponent with the weighted vague integral.
  rw [hsum]
  rw [vagueIntegralWeightedToRealSum (E := E) fs (fun i ↦ L (Pi.single i (1 : ℝ))) μ]
  have hsumEq :
      ∑ i, L (Pi.single i (BoundedlyFiniteMeasure.nonnegativeVagueIntegral (fs i) μ)) =
        ∑ i, L (Pi.single i (1 : ℝ)) *
          BoundedlyFiniteMeasure.nonnegativeVagueIntegral (fs i) μ :=
    Finset.sum_congr rfl fun i _ ↦ hsingle i
  congr 1
  congr 1
  exact congrArg (fun r : ℝ ↦ (r : ℂ)) hsumEq

/-- Mapping the tuple law through `MeasurableEquiv.toLp` is the same as
mapping directly by the `WithLp.toLp`-transported tuple map. -/
private theorem tupleLawMapToLpEq
    {n : ℕ} (fs : Fin n → C_c(E, ℝ≥0))
    (P : ProbabilityMeasure (BoundedlyFiniteMeasure E)) :
    Measure.map (fun ν ↦ WithLp.toLp 2 (BoundedlyFiniteMeasure.integralTuple fs ν))
      (P : Measure (BoundedlyFiniteMeasure E)) =
      Measure.map (MeasurableEquiv.toLp 2 (Fin n → ℝ))
        (Measure.map (BoundedlyFiniteMeasure.integralTuple fs)
          (P : Measure (BoundedlyFiniteMeasure E))) := by
  -- Proof comment: collapse the two successive pushforwards to one pushforward by the composed
  -- tuple map.
  symm
  rw [AEMeasurable.map_map_of_aemeasurable
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.aemeasurable
    (BoundedlyFiniteMeasure.measurable_integralTuple fs).aemeasurable]
  rfl

/-- The Euclidean inner product against a transported tuple is the
weighted sum of its coordinates. -/
private theorem innerToLpTestIntegralTupleEqWeightedProbe
    {n : ℕ} (fs : Fin n → C_c(E, ℝ≥0)) (t : EuclideanSpace ℝ (Fin n))
    (ν : BoundedlyFiniteMeasure E) :
    inner ℝ t (WithLp.toLp 2 (BoundedlyFiniteMeasure.integralTuple fs ν)) =
      ∑ i, t i * BoundedlyFiniteMeasure.nonnegativeVagueIntegral (fs i) ν := by
  -- Proof comment: `PiLp.inner_apply` reduces the Euclidean inner product to a coordinate sum.
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change inner ℝ (t i) (BoundedlyFiniteMeasure.integralTuple fs ν i) = _
  rw [BoundedlyFiniteMeasure.integralTuple_apply]
  simpa using (RCLike.inner_apply' (t i) (BoundedlyFiniteMeasure.nonnegativeVagueIntegral (fs i) ν))

/-- Agreement of all law-level characteristic-function values implies
agreement of every finite-dimensional law of test-integral tuples. -/
private theorem testIntegralTupleLawEqOfCharacteristicAgreement
    (P Q : ProbabilityMeasure (BoundedlyFiniteMeasure E))
    (hChar :
      ∀ f : C_c(E, ℝ),
        characteristicFunctional P f =
          characteristicFunctional Q f) :
    ∀ n : ℕ, ∀ fs : Fin n → C_c(E, ℝ≥0),
      Measure.map (BoundedlyFiniteMeasure.integralTuple fs) (P : Measure (BoundedlyFiniteMeasure E)) =
        Measure.map (BoundedlyFiniteMeasure.integralTuple fs) (Q : Measure (BoundedlyFiniteMeasure E)) :=
by
  intro n fs
  -- Compare the characteristic functions directly on the real tuple space `Fin n → ℝ`.
  refine Measure.ext_of_charFunDual <| funext fun L ↦ ?_
  -- Proof comment: rewrite both tuple-law probes as characteristic functions of weighted test
  -- integrals and then apply the hypothesis `hChar`.
  rw [tupleLawCharFunDualEqCharacteristicProbe (E := E) fs P L,
    tupleLawCharFunDualEqCharacteristicProbe (E := E) fs Q L]
  exact hChar _

/-- Agreement of all law-level Laplace-transform values implies agreement
of every finite-dimensional law of test-integral tuples. -/
private theorem testIntegralTupleLawEqOfLaplaceAgreement
    (P Q : ProbabilityMeasure (BoundedlyFiniteMeasure E))
    (hLaplace :
      ∀ f : C_c(E, ℝ≥0),
        laplaceTransform P f =
          laplaceTransform Q f) :
    ∀ n : ℕ, ∀ fs : Fin n → C_c(E, ℝ≥0),
      Measure.map (BoundedlyFiniteMeasure.integralTuple fs) (P : Measure (BoundedlyFiniteMeasure E)) =
        Measure.map (BoundedlyFiniteMeasure.integralTuple fs) (Q : Measure (BoundedlyFiniteMeasure E)) :=
by
  intro n fs
  let Y : BoundedlyFiniteMeasure E → EuclideanSpace ℝ (Fin n) :=
    fun ν ↦ WithLp.toLp 2 (BoundedlyFiniteMeasure.integralTuple fs ν)
  have hYmeas : Measurable Y :=
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp
      (BoundedlyFiniteMeasure.measurable_integralTuple fs)
  let μP : Measure (EuclideanSpace ℝ (Fin n)) :=
    Measure.map Y (P : Measure (BoundedlyFiniteMeasure E))
  let μQ : Measure (EuclideanSpace ℝ (Fin n)) :=
    Measure.map Y (Q : Measure (BoundedlyFiniteMeasure E))
  have hμP_def : μP = Measure.map Y (P : Measure (BoundedlyFiniteMeasure E)) := rfl
  have hμQ_def : μQ = Measure.map Y (Q : Measure (BoundedlyFiniteMeasure E)) := rfl
  have hOrthantMeas : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i} :=
    by
      have hInter :
          {x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i} =
            ⋂ i, {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x i} := by
              ext x
              simp
      rw [hInter]
      exact MeasurableSet.iInter fun i ↦
        measurableSet_le measurable_const
          (PiLp.continuous_apply (p := 2) (β := fun _ : Fin n ↦ ℝ) i).measurable
  have hμP_nonneg : ∀ᵐ x ∂μP, ∀ i, 0 ≤ x i := by
    -- Proof comment: every coordinate of the transported tuple is a nonnegative vague integral.
    rw [hμP_def, ae_map_iff hYmeas.aemeasurable hOrthantMeas]
    · exact Filter.Eventually.of_forall fun ν i ↦ by
        simp [Y, BoundedlyFiniteMeasure.integralTuple]
        exact integral_nonneg fun x ↦ NNReal.coe_nonneg ((fs i) x)
  have hμQ_nonneg : ∀ᵐ x ∂μQ, ∀ i, 0 ≤ x i := by
    -- Proof comment: the same pointwise nonnegativity holds for the `Q`-law tuple map.
    rw [hμQ_def, ae_map_iff hYmeas.aemeasurable hOrthantMeas]
    · exact Filter.Eventually.of_forall fun ν i ↦ by
        simp [Y, BoundedlyFiniteMeasure.integralTuple]
        exact integral_nonneg fun x ↦ NNReal.coe_nonneg ((fs i) x)
  have hmgf :
      ∀ t : EuclideanSpace ℝ (Fin n),
        (∀ i, 0 ≤ t i) →
          ProbabilityTheory.mgf (fun x ↦ -inner ℝ t x) μP 1 =
            ProbabilityTheory.mgf (fun x ↦ -inner ℝ t x) μQ 1 := by
    intro t ht
    have hInnerMeas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ -inner ℝ t x) := by
      fun_prop
    have hExpMeasP :
        AEStronglyMeasurable
          (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (1 * -inner ℝ t x))
          (Measure.map Y (P : Measure (BoundedlyFiniteMeasure E))) := by
      exact ((measurable_const.mul hInnerMeas).exp).aestronglyMeasurable
    have hExpMeasQ :
        AEStronglyMeasurable
          (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (1 * -inner ℝ t x))
          (Measure.map Y (Q : Measure (BoundedlyFiniteMeasure E))) := by
      exact ((measurable_const.mul hInnerMeas).exp).aestronglyMeasurable
    let a : Fin n → ℝ≥0 := fun i ↦ ⟨t i, ht i⟩
    -- Proof comment: rewrite both mgfs back to the law-level Laplace transform at the weighted
    -- test function `∑ i, a i • fs i`.
    calc
      ProbabilityTheory.mgf (fun x ↦ -inner ℝ t x) μP 1
          = laplaceTransform P (∑ i, a i • fs i) := by
              rw [hμP_def]
              calc
                ProbabilityTheory.mgf (fun x ↦ -inner ℝ t x)
                    (Measure.map Y (P : Measure (BoundedlyFiniteMeasure E))) 1
                    =
                    ProbabilityTheory.mgf
                      (fun ν ↦ -inner ℝ t (Y ν))
                      (P : Measure (BoundedlyFiniteMeasure E)) 1 := by
                        exact ProbabilityTheory.mgf_map
                          (μ := (P : Measure (BoundedlyFiniteMeasure E)))
                          (Y := Y)
                          (X := fun x : EuclideanSpace ℝ (Fin n) ↦ -inner ℝ t x)
                          hYmeas.aemeasurable
                          hExpMeasP
                _ = laplaceTransform P (∑ i, a i • fs i) := by
                      rw [ProbabilityTheory.mgf, laplaceTransform]
                      refine integral_congr_ae <| Filter.Eventually.of_forall fun ν ↦ ?_
                      dsimp [Y]
                      rw [innerToLpTestIntegralTupleEqWeightedProbe (E := E) fs t ν,
                        ← BoundedlyFiniteMeasure.nonnegativeVagueIntegral_apply,
                        nonnegativeVagueIntegralWeightedSum (E := E) fs a ν]
                      simp only [one_mul]
                      rfl
      _ = laplaceTransform Q (∑ i, a i • fs i) := hLaplace _
      _ = ProbabilityTheory.mgf (fun x ↦ -inner ℝ t x) μQ 1 := by
            rw [hμQ_def]
            calc
              laplaceTransform Q (∑ i, a i • fs i)
                  = ProbabilityTheory.mgf
                      (fun ν ↦ -inner ℝ t (Y ν))
                      (Q : Measure (BoundedlyFiniteMeasure E)) 1 := by
                        rw [ProbabilityTheory.mgf, laplaceTransform]
                        refine integral_congr_ae <| Filter.Eventually.of_forall fun ν ↦ ?_
                        dsimp [Y]
                        rw [innerToLpTestIntegralTupleEqWeightedProbe (E := E) fs t ν,
                          ← BoundedlyFiniteMeasure.nonnegativeVagueIntegral_apply,
                          nonnegativeVagueIntegralWeightedSum (E := E) fs a ν]
                        simp only [one_mul]
                        rfl
              _ = ProbabilityTheory.mgf (fun x ↦ -inner ℝ t x)
                    (Measure.map Y (Q : Measure (BoundedlyFiniteMeasure E))) 1 := by
                        exact (ProbabilityTheory.mgf_map
                            (μ := (Q : Measure (BoundedlyFiniteMeasure E)))
                            (Y := Y)
                            (X := fun x : EuclideanSpace ℝ (Fin n) ↦ -inner ℝ t x)
                            hYmeas.aemeasurable
                            hExpMeasQ).symm
  have hμeq : μP = μQ :=
    Measure.ext_of_laplaceTransform_eq_on_nonnegativeOrthant
      (d := n) (μ := μP) (ν := μQ) hμP_nonneg hμQ_nonneg hmgf
  -- Proof comment: pull the transported-law equality back through the measurable equivalence.
  refine (MeasurableEquiv.toLp 2 (Fin n → ℝ)).map_measurableEquiv_injective ?_
  calc
    Measure.map (MeasurableEquiv.toLp 2 (Fin n → ℝ))
        (Measure.map (BoundedlyFiniteMeasure.integralTuple fs)
          (P : Measure (BoundedlyFiniteMeasure E)))
        = μP := (tupleLawMapToLpEq (E := E) fs P).symm
    _ = μQ := hμeq
    _ =
        Measure.map (MeasurableEquiv.toLp 2 (Fin n → ℝ))
          (Measure.map (BoundedlyFiniteMeasure.integralTuple fs)
            (Q : Measure (BoundedlyFiniteMeasure E))) := tupleLawMapToLpEq (E := E) fs Q

variable [PolishSpace E] [T2Space E]

/-- Two probability laws on boundedly finite measures are equal if and only if their Laplace
transforms agree on every nonnegative compactly supported continuous test function. The underlying
space is locally compact, Polish and Hausdorff with its Borel measurable structure. -/
theorem law_eq_iff_laplaceTransform_eq
    (P Q : ProbabilityMeasure (BoundedlyFiniteMeasure E)) :
    P = Q ↔
      ∀ f : C_c(E, ℝ≥0),
        laplaceTransform P f = laplaceTransform Q f :=
by
  constructor
  · intro hPQ f
    -- Proof comment: identical laws have identical expectations of every Laplace kernel.
    simp [hPQ]
  · intro hLaplace
    -- Proof comment: first upgrade the one-function Laplace agreement to equality of every finite
    -- tuple law, then use finite-dimensional law extensionality.
    refine
      BoundedlyFiniteMeasure.law_ext
        (E := E) (P := P) (Q := Q) ?_
    left
    exact testIntegralTupleLawEqOfLaplaceAgreement (E := E) P Q hLaplace

/-- Two probability laws on boundedly finite measures are equal if and only if their characteristic
functionals agree on every real-valued compactly supported continuous test function. The underlying
space is locally compact, Polish and Hausdorff with its Borel measurable structure. -/
theorem law_eq_iff_characteristicFunctional_eq
    (P Q : ProbabilityMeasure (BoundedlyFiniteMeasure E)) :
    P = Q ↔
      ∀ f : C_c(E, ℝ),
        characteristicFunctional P f =
          characteristicFunctional Q f :=
by
  constructor
  · intro hPQ f
    -- Proof comment: identical laws have identical expectations of every Fourier kernel.
    simp [hPQ]
  · intro hChar
    -- Proof comment: equality of all one-function characteristic values determines every finite
    -- tuple law, which determines the full random-measure laws.
    refine
      BoundedlyFiniteMeasure.law_ext
        (E := E) (P := P) (Q := Q) ?_
    left
    exact testIntegralTupleLawEqOfCharacteristicAgreement (E := E) P Q hChar

end LawExtensionality

end BoundedlyFiniteMeasure

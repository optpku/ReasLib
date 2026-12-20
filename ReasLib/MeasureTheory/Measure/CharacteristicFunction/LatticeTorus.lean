/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import ReasLib.Analysis.Fourier.LatticeTorus

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Plancherel for lattice measures

The characteristic function of a finite measure on `ℤ^d` is pulled back to the unit
torus through the centered chart scaled by `2π`. Its Fourier series converges uniformly
and has the singleton masses as coefficients.

Parseval on the torus gives `latticeMeasure_plancherel`: the sum of the squared
singleton masses equals the integral of the squared modulus of the characteristic
function over `latticeFrequencyCube d`, divided by `(2π)^d`.
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction
open scoped BigOperators Pointwise RealInnerProductSpace lp

namespace MeasureTheory

open LatticeFourier

/-- The characteristic function of a lattice measure pushed forward along `latticeEmbedding`,
pulled back to the unit torus through the centered chart rescaled by `2π`. -/
def latticeTorusCharFun {d : ℕ} (μ : Measure (Fin d → ℤ)) : UnitAddTorus (Fin d) → ℂ :=
  fun u ↦ charFun (μ.map latticeEmbedding) (rescaledTorusChart d u)

/-- On `(-1 / 2, 1 / 2]^d`, `latticeTorusCharFun` evaluates the lattice
characteristic function at the rescaled coordinate vector. -/
lemma latticeTorusCharFun_apply_of_mem {d : ℕ} (μ : Measure (Fin d → ℤ)) {y : Fin d → ℝ}
    (hy : y ∈ unitCube d) :
    latticeTorusCharFun (d := d) μ (fun i ↦ (y i : UnitAddCircle)) =
      charFun (μ.map latticeEmbedding) ((2 * Real.pi) • WithLp.toLp 2 y) := by
  simp [latticeTorusCharFun, rescaledTorusChart_apply_of_mem hy]

/-- The characteristic function of a finite lattice measure, pulled back to the unit torus,
is square integrable for normalized product Haar measure. -/
lemma latticeTorusCharFun_memLp {d : ℕ} (μ : Measure (Fin d → ℤ)) [IsFiniteMeasure μ] :
    MemLp (latticeTorusCharFun (d := d) μ) 2 (UnitAddTorus.haarProbability (Fin d)) := by
  have hchart : Measurable (LatticeFourier.rescaledTorusChart d) :=
    LatticeFourier.measurable_rescaledTorusChart
  have haestrongly :
      AEStronglyMeasurable (latticeTorusCharFun (d := d) μ) (UnitAddTorus.haarProbability (Fin d)) := by
    -- Proof comment: once the torus chart is packaged as a measurable map, `latticeTorusCharFun`
    -- inherits strong measurability from the characteristic function of the pushforward.
    have hstrong : StronglyMeasurable (charFun (μ.map latticeEmbedding)) :=
      MeasureTheory.stronglyMeasurable_charFun (μ := μ.map latticeEmbedding)
    exact (hstrong.comp_measurable hchart).aestronglyMeasurable
  -- Proof comment: the characteristic function is uniformly bounded by the total mass, so the
  -- finite-measure `MemLp.of_bound` criterion applies.
  refine MemLp.of_bound haestrongly ((μ.map latticeEmbedding).real Set.univ) ?_
  filter_upwards with u
  simpa [latticeTorusCharFun] using
    (MeasureTheory.norm_charFun_le (μ := μ.map latticeEmbedding) (LatticeFourier.rescaledTorusChart d u))

/-- The `L²` class of the torus pullback of a finite lattice measure’s characteristic function,
with respect to normalized product Haar measure. -/
noncomputable abbrev latticeTorusCharLp {d : ℕ} (μ : Measure (Fin d → ℤ)) [IsFiniteMeasure μ] :
    Lp ℂ 2 (UnitAddTorus.haarProbability (Fin d)) :=
  (latticeTorusCharFun_memLp (d := d) μ).toLp (latticeTorusCharFun (d := d) μ)

/-- The singleton masses of a finite lattice measure form a summable
family. -/
lemma summable_latticeSingletonMass {d : ℕ} (μ : Measure (Fin d → ℤ)) [IsFiniteMeasure μ] :
    Summable (fun x : Fin d → ℤ => μ.real ({x} : Set (Fin d → ℤ))) := by
  have htsum_eq :
      (∑' x : Fin d → ℤ, μ ({x} : Set (Fin d → ℤ))) = μ Set.univ := by
    simpa using
      ((μ : Measure (Fin d → ℤ)).tsum_indicator_apply_singleton Set.univ MeasurableSet.univ)
  have htsum : (∑' x : Fin d → ℤ, μ ({x} : Set (Fin d → ℤ))) ≠ ⊤ := by
    rw [htsum_eq]
    exact measure_ne_top μ Set.univ
  -- Proof comment: the singleton masses are summable because their `ENNReal` sum is the finite
  -- total mass of `μ`, and `measureReal` is just `toReal`.
  simpa [MeasureTheory.measureReal_def] using
    (ENNReal.summable_toReal htsum :
      Summable (fun x : Fin d → ℤ => (μ ({x} : Set (Fin d → ℤ))).toReal))

/-- The squared singleton masses of a finite lattice measure form a
summable family. -/
lemma summable_sq_latticeSingletonMass {d : ℕ} (μ : Measure (Fin d → ℤ)) [IsFiniteMeasure μ] :
    Summable (fun x : Fin d → ℤ => μ.real ({x} : Set (Fin d → ℤ)) ^ 2) := by
  let totalMass : ℝ := μ.real Set.univ
  have hmass : Summable (fun x : Fin d → ℤ => μ.real ({x} : Set (Fin d → ℤ))) :=
    summable_latticeSingletonMass (d := d) μ
  refine (hmass.mul_left totalMass).of_nonneg_of_le ?_ ?_
  · intro x
    positivity
  · intro x
    have hnonneg : 0 ≤ μ.real ({x} : Set (Fin d → ℤ)) := MeasureTheory.measureReal_nonneg
    have hle :
        μ.real ({x} : Set (Fin d → ℤ)) ≤ totalMass := by
      simpa [totalMass] using
        (MeasureTheory.measureReal_mono (show ({x} : Set (Fin d → ℤ)) ⊆ Set.univ by simp))
    -- Proof comment: each singleton mass is bounded by the total mass, so `a^2 ≤ totalMass * a`.
    rw [pow_two]
    nlinarith

/-- The singleton masses define an `ℓ²` coefficient family on
`ℤ^d`. -/
lemma memℓp_latticeSingletonMass {d : ℕ} (μ : Measure (Fin d → ℤ)) [IsFiniteMeasure μ] :
    Memℓp (fun x : Fin d → ℤ => (μ.real ({x} : Set (Fin d → ℤ)) : ℂ)) 2 := by
  refine memℓp_gen ?_
  -- Proof comment: the `ℓ²` norm is exactly the summable family of squared singleton masses.
  simpa [Complex.norm_real, MeasureTheory.measureReal_nonneg] using
    summable_sq_latticeSingletonMass (d := d) μ

/-- The singleton masses packaged as an `ℓ²(ℤ^d, ℂ)` vector. -/
noncomputable def latticeSingletonMassℓ2 {d : ℕ} (μ : Measure (Fin d → ℤ)) [IsFiniteMeasure μ] :
    ℓ²(Fin d → ℤ, ℂ) :=
  ⟨fun x ↦ (μ.real ({x} : Set (Fin d → ℤ)) : ℂ), memℓp_latticeSingletonMass (d := d) μ⟩

/-- The lattice singleton masses define a summable Fourier series on
`UnitAddTorus (Fin d)`. -/
lemma summable_latticeTorusFourierTerms {d : ℕ} (μ : Measure (Fin d → ℤ)) [IsFiniteMeasure μ] :
    Summable
      (fun x : Fin d → ℤ => (μ.real ({x} : Set (Fin d → ℤ)) : ℂ) • UnitAddTorus.mFourier x) := by
  -- Proof comment: `mFourier x` has unit norm, so summability reduces to the summable singleton
  -- masses.
  refine Summable.of_norm_bounded (summable_latticeSingletonMass (d := d) μ) ?_
  intro x
  have hnonneg : 0 ≤ μ.real ({x} : Set (Fin d → ℤ)) := MeasureTheory.measureReal_nonneg
  rw [norm_smul, UnitAddTorus.mFourier_norm, mul_one, Complex.norm_real]
  simp [abs_of_nonneg hnonneg]

/-- The torus Fourier series with singleton-mass coefficients. -/
noncomputable def latticeTorusFourierSeries {d : ℕ} (μ : Measure (Fin d → ℤ)) [IsFiniteMeasure μ] :
    C(UnitAddTorus (Fin d), ℂ) :=
  ∑' x : Fin d → ℤ, (μ.real ({x} : Set (Fin d → ℤ)) : ℂ) • UnitAddTorus.mFourier x

/-- The torus chart turns the characteristic-function kernel `innerProbChar` into the
standard torus monomial. -/
lemma innerProbChar_rescaledTorusChart_eq_mFourier {d : ℕ} (u : UnitAddTorus (Fin d))
    (x : Fin d → ℤ) :
    innerProbChar (LatticeFourier.rescaledTorusChart d u) (latticeEmbedding x) =
      UnitAddTorus.mFourier x u := by
  let ySub := UnitAddTorus.measurableEquivPiIoc (LatticeFourier.centeredChartBase d) u
  let y : Fin d → ℝ := ySub.1
  have hy : y ∈ LatticeFourier.unitCube d := by
    intro i
    exact ySub.2 i
  have hu :
      u = fun i ↦ (y i : UnitAddCircle) := by
    have hsymm :
        (UnitAddTorus.measurableEquivPiIoc (LatticeFourier.centeredChartBase d)).symm ySub = u :=
      (UnitAddTorus.measurableEquivPiIoc (LatticeFourier.centeredChartBase d)).symm_apply_apply u
    have hcoe :
        (UnitAddTorus.measurableEquivPiIoc (LatticeFourier.centeredChartBase d)).symm ySub =
          fun i ↦ (y i : UnitAddCircle) := by
      dsimp [y]
    exact hsymm.symm.trans hcoe
  -- Proof comment: evaluate the chart on its preferred representative and reuse the already
  -- normalized lattice-kernel computation on the half cube.
  have hkernel := LatticeFourier.mFourier_neg_apply_coe (d := d) (-x) y
  have hphase :
      Complex.exp (((⟪latticeEmbedding x, (2 * Real.pi) • WithLp.toLp 2 y⟫ : ℝ) * Complex.I)) =
        Complex.exp (-((⟪(2 * Real.pi) • WithLp.toLp 2 y, latticeEmbedding (-x)⟫ : ℝ) *
          Complex.I)) := by
    congr 1
    have hneg : latticeEmbedding (-x) = -(latticeEmbedding x) := by
      ext i
      simp [latticeEmbedding]
    rw [hneg, inner_neg_right, real_inner_comm]
    simp [mul_comm]
  have hkernel' :
      Complex.exp (-((⟪(2 * Real.pi) • WithLp.toLp 2 y, latticeEmbedding (-x)⟫ : ℝ) *
        Complex.I)) =
        UnitAddTorus.mFourier x (fun i ↦ (y i : UnitAddCircle)) := by
    simpa using hkernel.symm
  -- Proof comment: after commuting the real inner product and rewriting `-x`, the characteristic-function kernel
  -- has exactly the phase from the `LatticeFourier.mFourier_neg_apply_coe` lemma.
  rw [hu, innerProbChar_apply, LatticeFourier.rescaledTorusChart_apply_of_mem (d := d) hy]
  exact hphase.trans hkernel'

/-- The singleton-mass Fourier series agrees pointwise with the torus
pullback `latticeTorusCharFun`. -/
lemma latticeTorusFourierSeries_apply_eq_charFun {d : ℕ}
    (μ : Measure (Fin d → ℤ)) [IsFiniteMeasure μ] (u : UnitAddTorus (Fin d)) :
    latticeTorusFourierSeries (d := d) μ u = latticeTorusCharFun (d := d) μ u := by
  rw [latticeTorusFourierSeries]
  have htsum :
      (∑' x : Fin d → ℤ, (μ.real ({x} : Set (Fin d → ℤ)) : ℂ) • UnitAddTorus.mFourier x) u =
        ∑' x : Fin d → ℤ, ((μ.real ({x} : Set (Fin d → ℤ)) : ℂ) • UnitAddTorus.mFourier x) u := by
    simpa using (ContinuousMap.tsum_apply (summable_latticeTorusFourierTerms (d := d) μ) u).symm
  rw [htsum]
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  have hInt :
      Integrable (fun x : Fin d → ℤ =>
        innerProbChar (LatticeFourier.rescaledTorusChart d u) (latticeEmbedding x)) μ := by
    refine Integrable.of_bound ((measurable_of_countable _).aestronglyMeasurable) 1 ?_
    filter_upwards with x
    rw [innerProbChar_apply]
    exact
      (show
        ‖Complex.exp (((⟪latticeEmbedding x, LatticeFourier.rescaledTorusChart d u⟫ : ℝ) * Complex.I))‖ ≤ 1
        from le_of_eq (Complex.norm_exp_ofReal_mul_I _))
  have hchar :
      latticeTorusCharFun (d := d) μ u =
        ∑' x : Fin d → ℤ,
          μ.real ({x} : Set (Fin d → ℤ)) *
            innerProbChar (LatticeFourier.rescaledTorusChart d u) (latticeEmbedding x) := by
    -- Proof comment: expand `charFun` as the countable integral of the lattice Fourier kernel.
    rw [latticeTorusCharFun, charFun_eq_integral_innerProbChar]
    rw [integral_map (measurable_of_countable latticeEmbedding).aemeasurable (by fun_prop)]
    simpa [smul_eq_mul] using (MeasureTheory.integral_countable (μ := μ) hInt)
  calc
    ∑' x : Fin d → ℤ, (μ.real ({x} : Set (Fin d → ℤ)) : ℂ) * UnitAddTorus.mFourier x u
        = ∑' x : Fin d → ℤ,
            μ.real ({x} : Set (Fin d → ℤ)) *
              innerProbChar (LatticeFourier.rescaledTorusChart d u) (latticeEmbedding x) := by
            refine tsum_congr ?_
            intro x
            rw [innerProbChar_rescaledTorusChart_eq_mFourier (d := d) u x]
    _ = latticeTorusCharFun (d := d) μ u := hchar.symm

/-- The `L²` class of the singleton-mass Fourier series is exactly
`latticeTorusCharLp`. -/
lemma latticeTorusFourierSeries_toLp_eq_charLp {d : ℕ}
    (μ : Measure (Fin d → ℤ)) [IsFiniteMeasure μ] :
    ContinuousMap.toLp (E := ℂ) 2 (UnitAddTorus.haarProbability (Fin d)) ℂ
        (latticeTorusFourierSeries (d := d) μ) =
      latticeTorusCharLp (d := d) μ := by
  apply Lp.ext
  have hleft :
      ContinuousMap.toLp (E := ℂ) 2 (UnitAddTorus.haarProbability (Fin d)) ℂ
        (latticeTorusFourierSeries (d := d) μ)
        =ᵐ[UnitAddTorus.haarProbability (Fin d)] latticeTorusCharFun (d := d) μ := by
    refine (ContinuousMap.coeFn_toLp (UnitAddTorus.haarProbability (Fin d))
      (latticeTorusFourierSeries (d := d) μ)).trans ?_
    exact Filter.Eventually.of_forall
      (latticeTorusFourierSeries_apply_eq_charFun (d := d) μ)
  -- Proof comment: both `Lp` representatives agree almost everywhere with `latticeTorusCharFun`.
  exact hleft.trans (MeasureTheory.MemLp.coeFn_toLp (latticeTorusCharFun_memLp (d := d) μ)).symm

/-- The torus Fourier coefficient integral becomes the half-cube
integral of the rescaled characteristic function. -/
lemma mFourierCoeff_latticeTorusCharLp_eq_unitCubeIntegral {d : ℕ}
    (μ : Measure (Fin d → ℤ)) [IsFiniteMeasure μ] (x : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (latticeTorusCharLp (d := d) μ) x =
      ∫ y in LatticeFourier.unitCube d,
        Complex.exp (-((⟪(2 * Real.pi) • WithLp.toLp 2 y, latticeEmbedding x⟫ : ℝ) *
          Complex.I)) *
          charFun (μ.map latticeEmbedding) ((2 * Real.pi) • WithLp.toLp 2 y) ∂volume := by
  rw [UnitAddTorus.mFourierCoeff]
  have hLp :
      (fun u : UnitAddTorus (Fin d) ↦
        UnitAddTorus.mFourier (-x) u • latticeTorusCharLp (d := d) μ u) =ᵐ[UnitAddTorus.haarProbability (Fin d)]
      fun u ↦ UnitAddTorus.mFourier (-x) u • latticeTorusCharFun (d := d) μ u := by
    filter_upwards [MeasureTheory.MemLp.coeFn_toLp (latticeTorusCharFun_memLp (d := d) μ)] with u hu
    simp [hu]
  trans ∫ u, UnitAddTorus.mFourier (-x) u • latticeTorusCharFun μ u
      ∂(UnitAddTorus.haarProbability (Fin d))
  · exact integral_congr_ae hLp
  trans ∫ y in LatticeFourier.unitCube d,
    UnitAddTorus.mFourier (-x) (fun i ↦ (y i : UnitAddCircle)) •
      latticeTorusCharFun μ (fun i ↦ (y i : UnitAddCircle)) ∂volume
  · exact UnitAddTorus.integral_preimage _ (LatticeFourier.centeredChartBase d)
  refine integral_congr_ae ?_
  filter_upwards [MeasureTheory.ae_restrict_mem (measurableSet_unitCube d)]
    with y hyCube
  rw [smul_eq_mul, LatticeFourier.mFourier_neg_apply_coe, latticeTorusCharFun_apply_of_mem (μ := μ) hyCube]

/-- The squared `L²` norm of the torus pullback equals the integral of the squared modulus of the
rescaled lattice characteristic function over `(-1 / 2, 1 / 2]^d`. -/
lemma integral_sqNorm_latticeTorusCharLp_eq_unitCubeIntegral {d : ℕ}
    (μ : Measure (Fin d → ℤ)) [IsFiniteMeasure μ] :
    ∫ u, ‖latticeTorusCharLp (d := d) μ u‖ ^ 2 ∂(UnitAddTorus.haarProbability (Fin d)) =
      ∫ y in LatticeFourier.unitCube d,
        ‖charFun (μ.map latticeEmbedding) ((2 * Real.pi) • WithLp.toLp 2 y)‖ ^ 2 ∂volume := by
  have hLp :
      ∫ u, ‖latticeTorusCharLp (d := d) μ u‖ ^ 2 ∂(UnitAddTorus.haarProbability (Fin d)) =
        ∫ u, ‖latticeTorusCharFun (d := d) μ u‖ ^ 2 ∂(UnitAddTorus.haarProbability (Fin d)) := by
    refine integral_congr_ae ?_
    filter_upwards [MeasureTheory.MemLp.coeFn_toLp (latticeTorusCharFun_memLp (d := d) μ)] with u hu
    simp [hu]
  calc
    ∫ u, ‖latticeTorusCharLp (d := d) μ u‖ ^ 2 ∂(UnitAddTorus.haarProbability (Fin d)) =
        ∫ u, ‖latticeTorusCharFun (d := d) μ u‖ ^ 2 ∂(UnitAddTorus.haarProbability (Fin d)) := hLp
    _ = ∫ y in LatticeFourier.unitCube d,
          ‖latticeTorusCharFun (d := d) μ (fun i ↦ (y i : UnitAddCircle))‖ ^ 2 ∂volume := by
            exact UnitAddTorus.integral_preimage
              (fun u ↦ ‖latticeTorusCharFun μ u‖ ^ 2) (LatticeFourier.centeredChartBase d)
    _ = ∫ y in LatticeFourier.unitCube d,
          ‖charFun (μ.map latticeEmbedding) ((2 * Real.pi) • WithLp.toLp 2 y)‖ ^ 2 ∂volume := by
            refine integral_congr_ae ?_
            filter_upwards [ae_restrict_mem (measurableSet_unitCube d)] with y hyCube
            simp [latticeTorusCharFun_apply_of_mem (μ := μ) hyCube]

/-- The torus Fourier coefficients of the pulled-back characteristic
function are the singleton masses of `μ`. -/
lemma mFourierCoeff_latticeTorusCharLp {d : ℕ}
    (μ : Measure (Fin d → ℤ)) [IsFiniteMeasure μ] (x : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (latticeTorusCharLp (d := d) μ) x =
      (μ.real ({x} : Set (Fin d → ℤ)) : ℂ) := by
  have hsumSeries :
      HasSum
        (fun y : Fin d → ℤ =>
          (μ.real ({y} : Set (Fin d → ℤ)) : ℂ) • UnitAddTorus.mFourierLp 2 y)
        (ContinuousMap.toLp (E := ℂ) 2 (UnitAddTorus.haarProbability (Fin d)) ℂ
        (latticeTorusFourierSeries (d := d) μ)) := by
    -- Proof comment: push the pointwise Fourier series into `L²` through the continuous-to-`Lp`
    -- map, so Parseval's orthonormal-basis API applies directly.
    change HasSum (fun y : Fin d → ℤ ↦ (μ.real {y} : ℂ) •
      ContinuousMap.toLp (E := ℂ) 2 (UnitAddTorus.haarProbability (Fin d)) ℂ
        (UnitAddTorus.mFourier y)) _
    simpa only [latticeTorusFourierSeries, map_smul] using
      (ContinuousMap.toLp (E := ℂ) 2 (UnitAddTorus.haarProbability (Fin d)) ℂ :
        C(UnitAddTorus (Fin d), ℂ) →L[ℂ] Lp ℂ 2 (UnitAddTorus.haarProbability (Fin d))).hasSum
        ((summable_latticeTorusFourierTerms (d := d) μ).hasSum)
  have hreprSeries :
      HasSum
        (fun y : Fin d → ℤ =>
          (latticeSingletonMassℓ2 (d := d) μ y) • UnitAddTorus.mFourierLp 2 y)
        ((UnitAddTorus.mFourierBasis (d := Fin d)).repr.symm
          (latticeSingletonMassℓ2 (d := d) μ)) := by
    -- Proof comment: the torus Fourier basis reconstructs an `ℓ²` vector from its coordinates.
    simpa [UnitAddTorus.coe_mFourierBasis, latticeSingletonMassℓ2] using
      (UnitAddTorus.mFourierBasis (d := Fin d)).hasSum_repr_symm
        (latticeSingletonMassℓ2 (d := d) μ)
  have hseriesEq :
      ContinuousMap.toLp (E := ℂ) 2 (UnitAddTorus.haarProbability (Fin d)) ℂ
        (latticeTorusFourierSeries (d := d) μ) =
        (UnitAddTorus.mFourierBasis (d := Fin d)).repr.symm (latticeSingletonMassℓ2 (d := d) μ) :=
    hsumSeries.unique hreprSeries
  calc
    UnitAddTorus.mFourierCoeff (latticeTorusCharLp (d := d) μ) x
        = UnitAddTorus.mFourierCoeff
            (ContinuousMap.toLp (E := ℂ) 2 (UnitAddTorus.haarProbability (Fin d)) ℂ
              (latticeTorusFourierSeries (d := d) μ)) x := by
              rw [latticeTorusFourierSeries_toLp_eq_charLp (d := d) μ]
    _ = (UnitAddTorus.mFourierBasis (d := Fin d)).repr
          ((UnitAddTorus.mFourierBasis (d := Fin d)).repr.symm
            (latticeSingletonMassℓ2 (d := d) μ)) x := by
              rw [hseriesEq, ← UnitAddTorus.mFourierBasis_repr]
    _ = latticeSingletonMassℓ2 (d := d) μ x := by
          simp
    _ = (μ.real ({x} : Set (Fin d → ℤ)) : ℂ) := rfl

/-- The squared `L²` norm of the torus pullback equals the integral of
`‖charFun (μ.map latticeEmbedding)‖²` over `[-π, π)^d`, normalized by `((2π)^d)⁻¹`. -/
lemma integral_sqNorm_latticeTorusCharLp_eq_cubeIntegral {d : ℕ}
    (μ : Measure (Fin d → ℤ)) [IsFiniteMeasure μ] :
    ∫ u, ‖latticeTorusCharLp (d := d) μ u‖ ^ 2 ∂(UnitAddTorus.haarProbability (Fin d)) =
      (((2 * Real.pi) ^ d : ℝ)⁻¹ *
        ∫ t in latticeFrequencyCube d, ‖charFun (μ.map latticeEmbedding) t‖ ^ 2 ∂volume) := by
  let iocCube : Set (Fin d → ℝ) :=
    {y : Fin d → ℝ | ∀ i, y i ∈ Set.Ioc (-Real.pi) Real.pi}
  let icoCube : Set (Fin d → ℝ) :=
    {y : Fin d → ℝ | ∀ i, y i ∈ Set.Ico (-Real.pi) Real.pi}
  let sqNormChar : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t ↦ ‖charFun (μ.map latticeEmbedding) t‖ ^ 2
  have hrescale :
      ∫ y in LatticeFourier.unitCube d,
          ‖charFun (μ.map latticeEmbedding) ((2 * Real.pi) • WithLp.toLp 2 y)‖ ^ 2 ∂volume =
        (((2 * Real.pi : ℝ) ^ d)⁻¹) •
          ∫ y in iocCube, sqNormChar (WithLp.toLp 2 y) ∂volume := by
    -- Proof comment: rescaling `(-1/2, 1/2]^d` by `2π` produces the Jacobian factor `((2π)^d)⁻¹`
    -- and the coordinate cube `(-π, π]^d`.
    simpa [iocCube, sqNormChar, LatticeFourier.piCubeIoc] using
      (LatticeFourier.integral_unitCube_comp_two_pi_smul (d := d)
        (G := fun y : Fin d → ℝ => sqNormChar (WithLp.toLp 2 y)))
  have hiocIco :
      ∫ y in iocCube, sqNormChar (WithLp.toLp 2 y) ∂volume =
        ∫ y in icoCube, sqNormChar (WithLp.toLp 2 y) ∂volume := by
    rw [Measure.restrict_congr_set (LatticeFourier.piCubeIoc_ae_eq_piCubeIco d)]
  have hcoord :
      ∫ y in icoCube, sqNormChar (WithLp.toLp 2 y) ∂volume =
        ∫ t in latticeFrequencyCube d, sqNormChar t ∂volume := by
    -- Proof comment: the half-open coordinate cube and `latticeFrequencyCube d` are the same
    -- integral domain after the standard coordinate identification.
    simpa [icoCube, sqNormChar] using
      (coordinateIcoIntegralEqLatticeFrequencyCubeIntegral (d := d) (G := sqNormChar))
  calc
    ∫ u, ‖latticeTorusCharLp (d := d) μ u‖ ^ 2 ∂(UnitAddTorus.haarProbability (Fin d)) =
        ∫ y in LatticeFourier.unitCube d,
          ‖charFun (μ.map latticeEmbedding) ((2 * Real.pi) • WithLp.toLp 2 y)‖ ^ 2 ∂volume := by
            exact integral_sqNorm_latticeTorusCharLp_eq_unitCubeIntegral (d := d) μ
    _ = (((2 * Real.pi : ℝ) ^ d)⁻¹) • ∫ y in iocCube, sqNormChar (WithLp.toLp 2 y) ∂volume :=
          hrescale
    _ = (((2 * Real.pi : ℝ) ^ d)⁻¹) • ∫ y in icoCube, sqNormChar (WithLp.toLp 2 y) ∂volume := by
          rw [hiocIco]
    _ = (((2 * Real.pi : ℝ) ^ d)⁻¹ * ∫ t in latticeFrequencyCube d, sqNormChar t ∂volume) := by
          rw [hcoord, smul_eq_mul]
    _ = (((2 * Real.pi) ^ d : ℝ)⁻¹ *
          ∫ t in latticeFrequencyCube d, ‖charFun (μ.map latticeEmbedding) t‖ ^ 2 ∂volume) := by
          rfl

/-- For a finite measure `μ` on `ℤ^d`, the sum of the squared singleton masses equals the
integral of the squared modulus of its characteristic function over `[-π, π)^d`, normalized
by `((2π)^d)⁻¹`. -/
theorem latticeMeasure_plancherel (d : ℕ) (μ : Measure (Fin d → ℤ)) [IsFiniteMeasure μ] :
    (∑' x : Fin d → ℤ, μ.real ({x} : Set (Fin d → ℤ)) ^ 2) =
      (((2 * Real.pi) ^ d : ℝ)⁻¹ *
        ∫ t in latticeFrequencyCube d, ‖charFun (μ.map latticeEmbedding) t‖ ^ 2 ∂volume) := by
  have hs :
      HasSum (fun x : Fin d → ℤ => μ.real ({x} : Set (Fin d → ℤ)) ^ 2)
        (((2 * Real.pi) ^ d : ℝ)⁻¹ *
          ∫ t in latticeFrequencyCube d, ‖charFun (μ.map latticeEmbedding) t‖ ^ 2 ∂volume) := by
    -- Proof comment: Parseval on `UnitAddTorus (Fin d)` gives the sum of squared Fourier
    -- coefficients, then the coefficient and norm bridge lemmas rewrite that identity into the
    -- lattice-measure statement.
    convert (UnitAddTorus.hasSum_sq_mFourierCoeff (d := Fin d) (latticeTorusCharLp (d := d) μ))
      using 1
    · ext x
      rw [mFourierCoeff_latticeTorusCharLp]
      simp [Complex.norm_real]
    · exact (integral_sqNorm_latticeTorusCharLp_eq_cubeIntegral μ).symm
  -- Proof comment: `HasSum.tsum_eq` converts Parseval's series identity into the stated
  -- Plancherel formula.
  simpa using hs.tsum_eq

end MeasureTheory

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Moments.FiniteAlphabet
public import ReasLib.Probability.Entropy.Topology
public import ReasLib.Data.EReal.Infimum
import Mathlib.Analysis.Convex.Approximation
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rate functions on a finite alphabet

For a probability law on a finite alphabet realized by real vectors, this
module identifies two rates for a prescribed mean. The infimum of relative
entropy over laws with that mean equals the Legendre transform of the log
moment generating function. On the convex hull of the realized support the
entropy infimum is attained. Outside this hull the rate is infinite.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 23.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

universe u v

namespace ProbabilityTheory

/-- The contraction rate obtained from Sanov's theorem by minimizing relative entropy over all
probability measures on `α` with prescribed first moment `x`. -/
@[expose] def finiteAlphabetSanovRate {α : Type v} [MeasurableSpace α] [MeasurableSingletonClass α]
    {d : ℕ} [Fintype α] (μ : ProbabilityMeasure α) (v : α → Fin d → ℝ) (x : Fin d → ℝ) :
    ENNReal :=
  sInf ((fun ν : ProbabilityMeasure α ↦
    InformationTheory.klDiv (ν : Measure α) (μ : Measure α)) '' finiteAlphabetMomentFiber v x)

/-- The logarithmic moment generating function `Λ` of a finite-alphabet law `μ` pushed forward by
the coordinate realization `v`. -/
@[expose] def finiteAlphabetLogMGF {α : Type v} [MeasurableSpace α]
    [MeasurableSingletonClass α] {d : ℕ} [Fintype α] (μ : ProbabilityMeasure α)
    (v : α → Fin d → ℝ) (t : Fin d → ℝ) : ℝ :=
  Real.log <| ∑ a, ((μ {a} : NNReal) : ℝ) * Real.exp (∑ i, t i * v a i)

/-- The Legendre-transform rate function `Λ*` attached to the finite-alphabet law `μ`. -/
@[expose] def finiteAlphabetLegendreRate {α : Type v} [MeasurableSpace α]
    [MeasurableSingletonClass α] {d : ℕ} [Fintype α] (μ : ProbabilityMeasure α)
    (v : α → Fin d → ℝ) (x : Fin d → ℝ) : ENNReal :=
  ((sSup (Set.range fun t : Fin d → ℝ ↦
    (((∑ i, t i * x i) - finiteAlphabetLogMGF μ v t : ℝ) : EReal)))).toENNReal

/-- Expanding `finiteAlphabetLegendreRate μ v x` gives the Legendre-transform supremum of
`⟨t, x⟩ - Λ(t)` over all `t ∈ ℝ^d`, encoded as `Fin d → ℝ`. -/
theorem finiteAlphabetLegendreRate_def {α : Type v} [MeasurableSpace α]
    [MeasurableSingletonClass α] {d : ℕ} [Fintype α] (μ : ProbabilityMeasure α)
    (v : α → Fin d → ℝ) (x : Fin d → ℝ) :
    finiteAlphabetLegendreRate μ v x =
      ((sSup
        (Set.range fun t : Fin d → ℝ ↦
          (((∑ i, t i * x i) - finiteAlphabetLogMGF μ v t : ℝ) :
            EReal)))).toENNReal := by
  rfl

/-- The Legendre-transform rate is lower semicontinuous because it is an
`iSup` of continuous affine functions followed by `EReal.toENNReal`. -/
theorem lowerSemicontinuous_finiteAlphabetLegendreRate {α : Type v}
    [MeasurableSpace α] [MeasurableSingletonClass α] {d : ℕ} [Fintype α]
    (μ : ProbabilityMeasure α) (v : α → Fin d → ℝ) :
    LowerSemicontinuous (finiteAlphabetLegendreRate μ v) := by
  have hCore :
      LowerSemicontinuous fun x : Fin d → ℝ ↦
        ⨆ t : Fin d → ℝ,
          (((∑ i, t i * x i) - finiteAlphabetLogMGF μ v t : ℝ) : EReal) := by
    refine lowerSemicontinuous_iSup fun t ↦ ?_
    have hContReal :
        Continuous fun x : Fin d → ℝ ↦
          (∑ i, t i * x i) - finiteAlphabetLogMGF μ v t := by
      -- for fixed `t`, the Legendre summand is an affine continuous function of
      -- the point `x`.
      exact (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)).sub
        continuous_const
    exact (continuous_coe_real_ereal.comp hContReal).lowerSemicontinuous
  -- compose the extended-real supremum with the monotone continuous map
  -- `EReal.toENNReal`.
  unfold finiteAlphabetLegendreRate
  simp_rw [sSup_range]
  exact Continuous.comp_lowerSemicontinuous EReal.continuous_toENNReal hCore
    (fun _ _ hxy ↦ EReal.toENNReal_le_toENNReal hxy)

/-- Every fiber witness bounds the affine Legendre summand by its
relative entropy. This is the finite-alphabet Gibbs inequality obtained by comparing `ν` with the
tilted law of `μ`. -/
private theorem finiteAlphabetAffineGap_le_klDiv_of_memFiber {α : Type v}
    [MeasurableSpace α] [MeasurableSingletonClass α] {d : ℕ} [Fintype α]
    (μ : ProbabilityMeasure α) (v : α → Fin d → ℝ) {ν : ProbabilityMeasure α}
    {x : Fin d → ℝ} (hνx : ν ∈ finiteAlphabetMomentFiber v x) (t : Fin d → ℝ) :
    (((∑ i, t i * x i) - finiteAlphabetLogMGF μ v t : ℝ) : EReal) ≤
      (InformationTheory.klDiv (ν : Measure α) (μ : Measure α) : EReal) := by
  let f : α → ℝ := fun a ↦ ∑ i, t i * v a i
  have hfν : Integrable f (ν : Measure α) := Integrable.of_finite
  have hExpμ : Integrable (fun a ↦ Real.exp (f a)) (μ : Measure α) := Integrable.of_finite
  by_cases hklTop : InformationTheory.klDiv (ν : Measure α) (μ : Measure α) = ⊤
  · -- if the KL divergence is already infinite, the affine gap bound is trivial.
    simp [hklTop]
  · have hklFinite : InformationTheory.klDiv (ν : Measure α) (μ : Measure α) ≠ ⊤ := hklTop
    rcases InformationTheory.klDiv_ne_top_iff.mp hklFinite with ⟨h_ac, h_int⟩
    have h_ac_tilted :
        (ν : Measure α) ≪ (μ : Measure α).tilted f := by
      exact h_ac.trans (MeasureTheory.absolutelyContinuous_tilted (μ := (μ : Measure α)) hExpμ)
    have h_int_tilted :
        Integrable (MeasureTheory.llr (ν : Measure α) ((μ : Measure α).tilted f))
          (ν : Measure α) := by
      exact MeasureTheory.integrable_llr_tilted_right h_ac hfν h_int hExpμ
    have hMoment : ∫ a, f a ∂(ν : Measure α) = ∑ i, t i * x i := by
      have hνx' : finiteAlphabetFirstMoment v ν = x := by
        simpa [finiteAlphabetMomentFiber] using hνx
      -- expand the finite integral and then rewrite each coordinate using the
      -- fiber identity `finiteAlphabetFirstMoment v ν = x`.
      rw [MeasureTheory.integral_fintype (μ := (ν : Measure α)) (f := f) hfν]
      simp only [f, smul_eq_mul]
      calc
        ∑ a, (ν : Measure α).real {a} * ∑ i, t i * v a i
            = ∑ a, ∑ i, (ν : Measure α).real {a} * (t i * v a i) := by
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                rw [Finset.mul_sum]
        _ = ∑ i, ∑ a, (ν : Measure α).real {a} * (t i * v a i) := by
              rw [Finset.sum_comm]
        _ = ∑ i, t i * ∑ a, (ν : Measure α).real {a} * v a i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              calc
                ∑ a, (ν : Measure α).real {a} * (t i * v a i)
                    = ∑ a, t i * ((ν : Measure α).real {a} * v a i) := by
                        refine Finset.sum_congr rfl fun a _ ↦ ?_
                        ring
                _ = t i * ∑ a, (ν : Measure α).real {a} * v a i := by
                      rw [Finset.mul_sum]
        _ = ∑ i, t i * x i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hCoord : ∑ a, (ν : Measure α).real {a} * v a i = x i := by
                simpa only [finiteAlphabetFirstMoment, ProbabilityMeasure.measureReal_eq_coe_coeFn] using
                  congrArg (fun y : Fin d → ℝ ↦ y i) hνx'
              rw [hCoord]
    have hLogMgf :
        Real.log (∫ a, Real.exp (f a) ∂(μ : Measure α)) =
          finiteAlphabetLogMGF μ v t := by
      -- on the finite alphabet, the normalization constant of the tilt is exactly
      -- the log moment generating function.
      rw [MeasureTheory.integral_fintype (μ := (μ : Measure α)) (f := fun a ↦ Real.exp (f a))
        hExpμ]
      have hMass :
          ∀ a : α, (μ : Measure α).real {a} = (((μ {a} : NNReal) : ℝ)) := by
        intro a
        exact ProbabilityMeasure.measureReal_eq_coe_coeFn μ {a}
      have hSumMass :
          ∑ a, (μ : Measure α).real {a} * Real.exp (f a) =
            ∑ a, (((μ {a} : NNReal) : ℝ)) * Real.exp (f a) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hMass a]
      calc
        Real.log (∑ a, (μ : Measure α).real {a} * Real.exp (f a))
            = Real.log (∑ a, (((μ {a} : NNReal) : ℝ)) * Real.exp (f a)) := by
                rw [hSumMass]
        _ = finiteAlphabetLogMGF μ v t := by
              simp [f, finiteAlphabetLogMGF]
    have hTiltedNonneg :
        0 ≤ (InformationTheory.klDiv (ν : Measure α) ((μ : Measure α).tilted f)).toReal := by
      exact ENNReal.toReal_nonneg
    have hRealFormula :
        (InformationTheory.klDiv (ν : Measure α) ((μ : Measure α).tilted f)).toReal =
          (InformationTheory.klDiv (ν : Measure α) (μ : Measure α)).toReal -
            ∫ a, f a ∂(ν : Measure α) +
              Real.log (∫ a, Real.exp (f a) ∂(μ : Measure α)) := by
      have hUniv :
          (ν : Measure α) Set.univ = ((μ : Measure α).tilted f) Set.univ := by
        rw [measure_univ, (MeasureTheory.isProbabilityMeasure_tilted hExpμ).measure_univ]
      have hUnivBase : (ν : Measure α) Set.univ = (μ : Measure α) Set.univ := by
        simp
      rw [InformationTheory.toReal_klDiv_of_measure_eq h_ac_tilted hUniv]
      rw [InformationTheory.toReal_klDiv_of_measure_eq h_ac hUnivBase]
      exact MeasureTheory.integral_llr_tilted_right h_ac hfν hExpμ h_int
    have hReal :
        (∑ i, t i * x i) - finiteAlphabetLogMGF μ v t ≤
          (InformationTheory.klDiv (ν : Measure α) (μ : Measure α)).toReal := by
      -- nonnegativity of the KL divergence against the tilted law rearranges to
      -- the desired affine-gap estimate.
      rw [hRealFormula, hMoment, hLogMgf] at hTiltedNonneg
      linarith
    have hEReal :
        (((∑ i, t i * x i) - finiteAlphabetLogMGF μ v t : ℝ) : EReal) ≤
          (((InformationTheory.klDiv (ν : Measure α) (μ : Measure α)).toReal : ℝ) : EReal) := by
      exact EReal.coe_le_coe hReal
    have hToRealLe :
        ((((InformationTheory.klDiv (ν : Measure α) (μ : Measure α)).toReal : ℝ)) : EReal) ≤
          (InformationTheory.klDiv (ν : Measure α) (μ : Measure α) : EReal) := by
      have hENN :
          ENNReal.ofReal ((InformationTheory.klDiv (ν : Measure α) (μ : Measure α)).toReal) ≤
            InformationTheory.klDiv (ν : Measure α) (μ : Measure α) := by
        simpa using
          (ENNReal.ofReal_toReal_le
            (a := InformationTheory.klDiv (ν : Measure α) (μ : Measure α)))
      simpa using
        (show ((ENNReal.ofReal
            ((InformationTheory.klDiv (ν : Measure α) (μ : Measure α)).toReal)) : EReal) ≤
            (InformationTheory.klDiv (ν : Measure α) (μ : Measure α) : EReal) from
          EReal.coe_ennreal_le_coe_ennreal_iff.2 hENN)
    exact hEReal.trans hToRealLe

/-- The Legendre-transform rate is always bounded above by the contracted
Sanov rate. This is the easy Jensen/Gibbs direction of the variational identity. -/
theorem finiteAlphabetLegendreRate_le_sanovRate {α : Type v}
    [MeasurableSpace α] [MeasurableSingletonClass α] {d : ℕ} [Fintype α]
    (μ : ProbabilityMeasure α) (v : α → Fin d → ℝ) (x : Fin d → ℝ) :
    finiteAlphabetLegendreRate μ v x ≤ finiteAlphabetSanovRate μ v x := by
  rw [finiteAlphabetLegendreRate_def]
  rw [finiteAlphabetSanovRate]
  have hEReal :
      sSup
          (Set.range fun t : Fin d → ℝ ↦
            (((∑ i, t i * x i) - finiteAlphabetLogMGF μ v t : ℝ) : EReal)) ≤
        sInf
          (((↑) : ENNReal → EReal) ''
            ((fun ν : ProbabilityMeasure α ↦
              InformationTheory.klDiv (ν : Measure α) (μ : Measure α)) ''
              finiteAlphabetMomentFiber v x)) := by
    refine sSup_le ?_
    rintro _ ⟨t, rfl⟩
    refine le_sInf ?_
    rintro _ ⟨_, ⟨ν, hνx, rfl⟩, rfl⟩
    exact finiteAlphabetAffineGap_le_klDiv_of_memFiber (μ := μ) (v := v) hνx t
  simpa [EReal.sInf_image_coe_ennreal] using EReal.toENNReal_le_toENNReal hEReal

/-- Outside the effective support hull, the Legendre transform is `⊤`.
The separating functional grows linearly along a ray while the log moment generating function is
controlled by the separator on the positive support. -/
theorem finiteAlphabetLegendreRate_eq_top_of_not_memSupportHull {α : Type v}
    [MeasurableSpace α] [MeasurableSingletonClass α] {d : ℕ} [Fintype α]
    (μ : ProbabilityMeasure α) (v : α → Fin d → ℝ) {x : Fin d → ℝ}
    (hx : x ∉ finiteAlphabetSupportHull μ v) :
    finiteAlphabetLegendreRate μ v x = ⊤ := by
  classical
  obtain ⟨l, u, hlu, hux⟩ :=
    geometric_hahn_banach_closed_point
      (s := finiteAlphabetSupportHull μ v) (x := x)
      (finiteAlphabetSupportHull_convex (μ := μ) (v := v))
      (finiteAlphabetSupportHull_isClosed (μ := μ) (v := v))
      hx
  let t : Fin d → ℝ := fun i ↦ l (fun j : Fin d ↦ if i = j then 1 else 0)
  have hSupportLt :
      ∀ a : α, (μ : Measure α) {a} ≠ 0 → ∑ i, t i * v a i < u := by
    intro a hμa
    have haHull : v a ∈ finiteAlphabetSupportHull μ v := by
      exact subset_convexHull ℝ _ ⟨⟨a, hμa⟩, rfl⟩
    have haLt : l (v a) < u := hlu _ haHull
    rw [show l (v a) = ∑ i, t i * v a i by
      simpa [t, smul_eq_mul, mul_comm] using l.toLinearMap.pi_apply_eq_sum_univ (v a)] at haLt
    exact haLt
  have hxGt : u < ∑ i, t i * x i := by
    rw [show l x = ∑ i, t i * x i by
      simpa [t, smul_eq_mul, mul_comm] using l.toLinearMap.pi_apply_eq_sum_univ x] at hux
    exact hux
  have hδ : 0 < ∑ i, t i * x i - u := sub_pos.mpr hxGt
  have hScaleSum :
      ∀ (n : ℕ) (y : Fin d → ℝ),
        ∑ i, (((n : ℝ) * t i) * y i) = (n : ℝ) * ∑ i, t i * y i := by
    intro n y
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hLogMgfLe :
      ∀ n : ℕ,
        finiteAlphabetLogMGF μ v (fun i ↦ (n : ℝ) * t i) ≤ (n : ℝ) * u := by
    intro n
    obtain ⟨a₀, ha₀⟩ := finiteAlphabet_exists_positiveSingletonMass μ
    let massTerm : α → ℝ :=
      fun a ↦ (((μ {a} : NNReal) : ℝ)) *
        Real.exp (∑ i, (((n : ℝ) * t i) * v a i))
    have hMassPos :
        0 < ∑ a : α, massTerm a := by
      have hμa₀_pos : 0 < (((μ {a₀} : NNReal) : ℝ)) := by
        exact ENNReal.toReal_pos (by simpa using ha₀) (measure_ne_top _ _)
      have hTermPos : 0 < massTerm a₀ := by
        have hExpPos :
            0 < Real.exp (∑ i, (((n : ℝ) * t i) * v a₀ i)) := Real.exp_pos _
        exact mul_pos hμa₀_pos hExpPos
      have hTermLe :
          massTerm a₀ ≤ ∑ a : α, massTerm a := by
        refine Finset.single_le_sum ?_ (by simp)
        intro a ha
        positivity
      exact lt_of_lt_of_le hTermPos hTermLe
    have hMassLe :
        ∑ a : α, massTerm a ≤ Real.exp ((n : ℝ) * u) := by
      calc
        ∑ a : α, massTerm a
            ≤ ∑ a : α, (((μ {a} : NNReal) : ℝ)) * Real.exp ((n : ℝ) * u) := by
                refine Finset.sum_le_sum fun a _ ↦ ?_
                by_cases hμa : (μ : Measure α) {a} = 0
                · have hWeightZero : (((μ {a} : NNReal) : ℝ)) = 0 := by
                    simp [hμa]
                  simp [massTerm, hWeightZero]
                · have hlt : ∑ i, t i * v a i < u := hSupportLt a hμa
                  have hle :
                      ∑ i, (((n : ℝ) * t i) * v a i) ≤ (n : ℝ) * u := by
                    rw [hScaleSum n (v a)]
                    exact mul_le_mul_of_nonneg_left hlt.le (by positivity)
                  have hExpLe :
                      Real.exp (∑ i, (((n : ℝ) * t i) * v a i)) ≤ Real.exp ((n : ℝ) * u) :=
                    Real.exp_le_exp.mpr hle
                  have hWeightNonneg : 0 ≤ (((μ {a} : NNReal) : ℝ)) := by
                    positivity
                  exact mul_le_mul_of_nonneg_left hExpLe hWeightNonneg
        _ = Real.exp ((n : ℝ) * u) * ∑ a : α, (((μ {a} : NNReal) : ℝ)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              ring
        _ = Real.exp ((n : ℝ) * u) := by
              rw [finiteAlphabet_sum_singletonMassReal μ, mul_one]
    -- the separator bounds every positive-support contribution by `exp (n * u)`,
    -- so the whole logarithmic moment generating function stays below `n * u`.
    change Real.log (∑ a : α, massTerm a) ≤ (n : ℝ) * u
    exact (Real.log_le_iff_le_exp hMassPos).2 hMassLe
  have hGapLower :
      ∀ n : ℕ,
        (n : ℝ) * (∑ i, t i * x i - u) ≤
          (∑ i, (((n : ℝ) * t i) * x i)) -
            finiteAlphabetLogMGF μ v (fun i ↦ (n : ℝ) * t i) := by
    intro n
    rw [hScaleSum n x]
    linarith [hLogMgfLe n]
  have hCoreTop :
      sSup (Set.range fun s : Fin d → ℝ ↦
        (((∑ i, s i * x i) - finiteAlphabetLogMGF μ v s : ℝ) :
          EReal)) = ⊤ := by
    rw [EReal.eq_top_iff_forall_lt]
    intro y
    obtain ⟨n, hn⟩ := exists_nat_gt (y / (∑ i, t i * x i - u))
    have hy :
        y < (n : ℝ) * (∑ i, t i * x i - u) := by
      exact (_root_.div_lt_iff₀ hδ).1 hn
    have hWitness :
        (y : EReal) <
          (((∑ i, (((n : ℝ) * t i) * x i)) -
              finiteAlphabetLogMGF μ v (fun i ↦ (n : ℝ) * t i) : ℝ) :
            EReal) := by
      exact_mod_cast (lt_of_lt_of_le hy (hGapLower n))
    exact
      lt_of_lt_of_le hWitness <|
        le_sSup ⟨fun i ↦ (n : ℝ) * t i, rfl⟩
  -- the Legendre supremum is unbounded above on the separating ray, so its
  -- `toENNReal` image is `⊤`.
  rw [finiteAlphabetLegendreRate_def, EReal.toENNReal_eq_top_iff]
  exact hCoreTop

/-- On the effective support hull, the contracted Sanov rate attains its
fiber minimum at an absolutely continuous witness. -/
theorem finiteAlphabetSanovRate_hasMinimizerOnFiber {α : Type v} [MeasurableSpace α]
    [MeasurableSingletonClass α] {d : ℕ} [Fintype α] (μ : ProbabilityMeasure α)
    (v : α → Fin d → ℝ) {x : Fin d → ℝ} (hx : x ∈ finiteAlphabetSupportHull μ v) :
    ∃ ν : ProbabilityMeasure α, ν ∈ finiteAlphabetMomentFiber v x ∧
      (ν : Measure α) ≪ (μ : Measure α) ∧
      InformationTheory.klDiv (ν : Measure α) (μ : Measure α) =
        finiteAlphabetSanovRate μ v x := by
  classical
  -- Local instance justification (proof-local temporary data): Weak compactness and entropy lower semicontinuity require a discrete alphabet topology.
  letI : TopologicalSpace α := ⊥
  -- Local instance justification (proof-local temporary data): The weak-topology results require a discreteness witness for the chosen alphabet topology.
  letI : DiscreteTopology α := ⟨rfl⟩
  obtain ⟨ν₀, hν₀x, hν₀ac⟩ :=
    exists_mem_finiteAlphabetMomentFiber_of_mem_supportHull (μ := μ) (v := v) hx
  have hFiberClosed : IsClosed (finiteAlphabetMomentFiber v x) := by
    -- the fiber is the preimage of the closed singleton `{x}` under the continuous
    -- first-moment map on the compact probability-measure space.
    exact isClosed_singleton.preimage (continuous_finiteAlphabetFirstMoment (v := v))
  have hFiberCompact : IsCompact (finiteAlphabetMomentFiber v x) := hFiberClosed.isCompact
  have hLscOn :
      LowerSemicontinuousOn
        (fun ν : ProbabilityMeasure α ↦ InformationTheory.klDiv (ν : Measure α) (μ : Measure α))
        (finiteAlphabetMomentFiber v x) :=
    (lowerSemicontinuous_relativeEntropyRate (μ := μ)).lowerSemicontinuousOn _
  obtain ⟨ν, hνx, hνmin⟩ :=
    hLscOn.exists_isMinOn ⟨ν₀, hν₀x⟩ hFiberCompact
  have hν₀Finite :
      InformationTheory.klDiv (ν₀ : Measure α) (μ : Measure α) ≠ ⊤ := by
    exact InformationTheory.klDiv_ne_top_iff.mpr ⟨hν₀ac, Integrable.of_finite⟩
  have hνLe :
      InformationTheory.klDiv (ν : Measure α) (μ : Measure α) ≤
        InformationTheory.klDiv (ν₀ : Measure α) (μ : Measure α) := by
    have hνmin' :
        ∀ ρ ∈ finiteAlphabetMomentFiber v x,
          InformationTheory.klDiv (ν : Measure α) (μ : Measure α) ≤
            InformationTheory.klDiv (ρ : Measure α) (μ : Measure α) := by
      simpa [isMinOn_iff] using hνmin
    exact hνmin' ν₀ hν₀x
  have hνFinite :
      InformationTheory.klDiv (ν : Measure α) (μ : Measure α) ≠ ⊤ :=
    ne_top_of_le_ne_top hν₀Finite hνLe
  have hνac : (ν : Measure α) ≪ (μ : Measure α) := by
    exact (InformationTheory.klDiv_ne_top_iff.mp hνFinite).1
  have hEq :
      InformationTheory.klDiv (ν : Measure α) (μ : Measure α) =
        finiteAlphabetSanovRate μ v x := by
    apply le_antisymm
    · rw [finiteAlphabetSanovRate]
      refine le_sInf ?_
      rintro _ ⟨ρ, hρx, rfl⟩
      have hνmin' :
          ∀ ρ ∈ finiteAlphabetMomentFiber v x,
            InformationTheory.klDiv (ν : Measure α) (μ : Measure α) ≤
              InformationTheory.klDiv (ρ : Measure α) (μ : Measure α) := by
        simpa [isMinOn_iff] using hνmin
      exact hνmin' ρ hρx
    · rw [finiteAlphabetSanovRate]
      exact sInf_le ⟨ν, hνx, rfl⟩
  exact ⟨ν, hνx, hνac, hEq⟩

/-- On the effective support hull, the contracted Sanov rate is finite. -/
theorem finiteAlphabetSanovRate_ne_top_of_memSupportHull {α : Type v} [MeasurableSpace α]
    [MeasurableSingletonClass α] {d : ℕ} [Fintype α] (μ : ProbabilityMeasure α)
    (v : α → Fin d → ℝ) {x : Fin d → ℝ} (hx : x ∈ finiteAlphabetSupportHull μ v) :
    finiteAlphabetSanovRate μ v x ≠ ⊤ := by
  obtain ⟨ν, hνx, hνac, hνEq⟩ :=
    finiteAlphabetSanovRate_hasMinimizerOnFiber (μ := μ) (v := v) hx
  -- the minimizing fiber witness is absolutely continuous, so its KL divergence is
  -- finite and therefore so is the contracted rate.
  rw [← hνEq]
  exact InformationTheory.klDiv_ne_top_iff.mpr ⟨hνac, Integrable.of_finite⟩

/-- The real-valued contracted Sanov rate is lower semicontinuous on the
effective support hull. -/
theorem lowerSemicontinuousOn_finiteAlphabetSanovRateReal_supportHull {α : Type v}
    [MeasurableSpace α] [MeasurableSingletonClass α] {d : ℕ} [Fintype α]
    (μ : ProbabilityMeasure α) (v : α → Fin d → ℝ) :
    LowerSemicontinuousOn
      (fun x : Fin d → ℝ ↦ (finiteAlphabetSanovRate μ v x).toReal)
      (finiteAlphabetSupportHull μ v) := by
  classical
  -- Local instance justification (proof-local temporary data): Weak compactness and entropy lower semicontinuity require a discrete alphabet topology.
  letI : TopologicalSpace α := ⊥
  -- Local instance justification (proof-local temporary data): The weak-topology results require a discreteness witness for the chosen alphabet topology.
  letI : DiscreteTopology α := ⟨rfl⟩
  rw [lowerSemicontinuousOn_iff_preimage_Iic]
  intro b
  by_cases hb : b < 0
  · refine ⟨∅, isClosed_empty, ?_⟩
    ext x
    constructor
    · rintro ⟨_, hxLe⟩
      -- the contracted rate is nonnegative, so no point can lie in a negative
      -- sublevel set.
      have hxLe' :
          (finiteAlphabetSanovRate μ v x).toReal ≤ b := by
        simpa using hxLe
      have hnonneg :
          0 ≤ (finiteAlphabetSanovRate μ v x).toReal := ENNReal.toReal_nonneg
      linarith
    · intro hx
      simp at hx
  · have hb0 : 0 ≤ b := le_of_not_gt hb
    let K : Set (ProbabilityMeasure α) :=
      {ν | InformationTheory.klDiv (ν : Measure α) (μ : Measure α) ≤ ENNReal.ofReal b}
    let V : Set (Fin d → ℝ) := finiteAlphabetFirstMoment v '' K
    have hKClosed : IsClosed K := by
      -- finite-alphabet relative entropy is lower semicontinuous, so each KL
      -- sublevel set in the compact probability-measure space is closed.
      exact (lowerSemicontinuous_relativeEntropyRate μ).isClosed_preimage (ENNReal.ofReal b)
    have hKCompact : IsCompact K := hKClosed.isCompact
    have hVClosed : IsClosed V := by
      -- the first-moment map is continuous, so the image of the compact KL sublevel
      -- set is compact and hence closed in `ℝ^d`.
      exact (hKCompact.image (continuous_finiteAlphabetFirstMoment (v := v))).isClosed
    refine ⟨V, hVClosed, ?_⟩
    ext x
    constructor
    · rintro ⟨hxHull, hxLe⟩
      obtain ⟨ν, hνx, hνac, hνEq⟩ :=
        finiteAlphabetSanovRate_hasMinimizerOnFiber (μ := μ) (v := v) hxHull
      have hRateNeTop :
          finiteAlphabetSanovRate μ v x ≠ ⊤ :=
        finiteAlphabetSanovRate_ne_top_of_memSupportHull (μ := μ) (v := v) hxHull
      have hRateLe :
          finiteAlphabetSanovRate μ v x ≤ ENNReal.ofReal b := by
        -- on the support hull, finiteness lets us convert the real sublevel
        -- condition back to an `ENNReal` bound.
        rw [← ENNReal.ofReal_toReal hRateNeTop]
        exact ENNReal.ofReal_le_ofReal hxLe
      have hKlLe :
          InformationTheory.klDiv (ν : Measure α) (μ : Measure α) ≤ ENNReal.ofReal b := by
        simpa [hνEq] using hRateLe
      refine ⟨hxHull, ?_⟩
      exact ⟨ν, hKlLe, by simpa [K, V, finiteAlphabetMomentFiber] using hνx⟩
    · rintro ⟨hxHull, hxV⟩
      rcases hxV with ⟨ν, hνK, hνx⟩
      have hRateLe :
          finiteAlphabetSanovRate μ v x ≤
            InformationTheory.klDiv (ν : Measure α) (μ : Measure α) := by
        -- any fiber witness bounds the contracted rate from above by the defining
        -- infimum over that fiber.
        rw [finiteAlphabetSanovRate]
        exact sInf_le ⟨ν, by simpa [finiteAlphabetMomentFiber] using hνx, rfl⟩
      exact ⟨hxHull, ENNReal.toReal_le_of_le_ofReal hb0 (hRateLe.trans hνK)⟩

/-- On the effective support hull, the real-valued contracted Sanov
rate is convex. -/
theorem convexOn_finiteAlphabetSanovRateReal_supportHull {α : Type v}
    [MeasurableSpace α] [MeasurableSingletonClass α] {d : ℕ} [Fintype α]
    (μ : ProbabilityMeasure α) (v : α → Fin d → ℝ) :
    ConvexOn ℝ (finiteAlphabetSupportHull μ v)
      (fun x : Fin d → ℝ ↦ (finiteAlphabetSanovRate μ v x).toReal) := by
  refine ⟨finiteAlphabetSupportHull_convex (μ := μ) (v := v), ?_⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨νx, hνxFiber, hνxAc, hνxEq⟩ :=
    finiteAlphabetSanovRate_hasMinimizerOnFiber (μ := μ) (v := v) hx
  obtain ⟨νy, hνyFiber, hνyAc, hνyEq⟩ :=
    finiteAlphabetSanovRate_hasMinimizerOnFiber (μ := μ) (v := v) hy
  let p : Set.Icc (0 : ℝ) 1 := ⟨a, ha, by linarith [hb, hab]⟩
  let νp : ProbabilityMeasure α :=
    ⟨unitInterval.toNNReal p • (νx : Measure α) +
        unitInterval.toNNReal (unitInterval.symm p) • (νy : Measure α), inferInstance⟩
  have hpSum : (p : ℝ) + (unitInterval.symm p : ℝ) = 1 := by
    simp [unitInterval.coe_symm_eq]
  have hMixedHull :
      (p : ℝ) • x + (unitInterval.symm p : ℝ) • y ∈ finiteAlphabetSupportHull μ v := by
    exact (finiteAlphabetSupportHull_convex (μ := μ) (v := v)) hx hy p.2.1
      (unitInterval.symm p).2.1 hpSum
  have hνpFiber :
      νp ∈ finiteAlphabetMomentFiber v ((p : ℝ) • x + (unitInterval.symm p : ℝ) • y) := by
    simpa [νp] using
      finiteAlphabetMixedWitness_memMomentFiber
        (v := v) (ν₁ := νx) (ν₂ := νy) (x := x) (y := y) (p := p) hνxFiber hνyFiber
  have hνpAc : (νp : Measure α) ≪ (μ : Measure α) :=
    (hνxAc.smul_left (unitInterval.toNNReal p)).add_left
      (hνyAc.smul_left (unitInterval.toNNReal (unitInterval.symm p)))
  have hνpFinite :
      InformationTheory.klDiv (νp : Measure α) (μ : Measure α) ≠ ⊤ :=
    InformationTheory.klDiv_ne_top_iff.mpr ⟨hνpAc, Integrable.of_finite⟩
  have hMixedRateNeTop :
      finiteAlphabetSanovRate μ v ((p : ℝ) • x + (unitInterval.symm p : ℝ) • y) ≠ ⊤ :=
    finiteAlphabetSanovRate_ne_top_of_memSupportHull (μ := μ) (v := v) hMixedHull
  have hMixedRateLe :
      finiteAlphabetSanovRate μ v ((p : ℝ) • x + (unitInterval.symm p : ℝ) • y) ≤
        InformationTheory.klDiv (νp : Measure α) (μ : Measure α) := by
    exact sInf_le ⟨νp, hνpFiber, rfl⟩
  have hMixedToRealLe :
      (finiteAlphabetSanovRate μ v
        ((p : ℝ) • x + (unitInterval.symm p : ℝ) • y)).toReal ≤
        (InformationTheory.klDiv (νp : Measure α) (μ : Measure α)).toReal := by
    exact (ENNReal.toReal_le_toReal hMixedRateNeTop hνpFinite).2 hMixedRateLe
  have hKlConvex :
      (InformationTheory.klDiv (νp : Measure α) (μ : Measure α)).toReal ≤
        (p : ℝ) * (finiteAlphabetSanovRate μ v x).toReal +
          (unitInterval.symm p : ℝ) *
            (finiteAlphabetSanovRate μ v y).toReal := by
    simpa [νp, hνxEq, hνyEq] using
      (InformationTheory.klDiv_toReal_le_convexCombination
        (μ := μ) (ν₁ := νx) (ν₂ := νy) hνxAc hνyAc p)
  have hSymmEq : (unitInterval.symm p : ℝ) = b := by
    have hSymmFormula : (unitInterval.symm p : ℝ) = 1 - a := by
      simp [p, unitInterval.coe_symm_eq]
    linarith [hab, hSymmFormula]
  have hMixedPointEq :
      a • x + b • y = (p : ℝ) • x + (unitInterval.symm p : ℝ) • y := by
    rw [← hSymmEq]
  have hCoeffEq :
      (p : ℝ) * (finiteAlphabetSanovRate μ v x).toReal +
          (unitInterval.symm p : ℝ) * (finiteAlphabetSanovRate μ v y).toReal =
        a * (finiteAlphabetSanovRate μ v x).toReal +
          b * (finiteAlphabetSanovRate μ v y).toReal := by
    rw [hSymmEq]
  -- `p` is only a packaged form of the convex coefficient `a`, so the mixed-point
  -- inequality above is exactly the `ConvexOn` inequality for the original coefficients `a` and
  -- `b`.
  calc
    (finiteAlphabetSanovRate μ v (a • x + b • y)).toReal
        = (finiteAlphabetSanovRate μ v
            ((p : ℝ) • x + (unitInterval.symm p : ℝ) • y)).toReal := by
              rw [hMixedPointEq]
    _ ≤ (p : ℝ) * (finiteAlphabetSanovRate μ v x).toReal +
          (unitInterval.symm p : ℝ) *
            (finiteAlphabetSanovRate μ v y).toReal := hMixedToRealLe.trans hKlConvex
    _ = a * (finiteAlphabetSanovRate μ v x).toReal +
          b * (finiteAlphabetSanovRate μ v y).toReal := by
            rw [hCoeffEq]

/-- The KL divergence of the exponential tilt of `μ` is exactly the
affine Legendre gap `⟨t, m(ν_t)⟩ - Λ(t)`. -/
private theorem finiteAlphabetTiltedKlDivToReal_eq_affineGap {α : Type v}
    [MeasurableSpace α] [MeasurableSingletonClass α] {d : ℕ} [Fintype α]
    (μ : ProbabilityMeasure α) (v : α → Fin d → ℝ) (t : Fin d → ℝ) :
    let f : α → ℝ := fun a ↦ ∑ i, t i * v a i
    let νt : ProbabilityMeasure α :=
      ⟨(μ : Measure α).tilted f, MeasureTheory.isProbabilityMeasure_tilted (Integrable.of_finite)⟩
    (InformationTheory.klDiv (νt : Measure α) (μ : Measure α)).toReal =
      (∑ i, t i * finiteAlphabetFirstMoment v νt i) -
        finiteAlphabetLogMGF μ v t := by
  classical
  let f : α → ℝ := fun a ↦ ∑ i, t i * v a i
  let νt : ProbabilityMeasure α :=
    ⟨(μ : Measure α).tilted f, MeasureTheory.isProbabilityMeasure_tilted (Integrable.of_finite)⟩
  have hExpμ : Integrable (fun a ↦ Real.exp (f a)) (μ : Measure α) := Integrable.of_finite
  have hνtAc : (νt : Measure α) ≪ (μ : Measure α) := by
    dsimp [νt]
    exact MeasureTheory.tilted_absolutelyContinuous (μ := (μ : Measure α)) f
  have hUniv :
      (νt : Measure α) Set.univ = (μ : Measure α) Set.univ := by
    simp
  have hMoment :
      ∫ a, f a ∂(νt : Measure α) = ∑ i, t i * finiteAlphabetFirstMoment v νt i := by
    rw [MeasureTheory.integral_fintype (μ := (νt : Measure α)) (f := f) Integrable.of_finite]
    simp only [f, smul_eq_mul]
    calc
      ∑ a, (νt : Measure α).real {a} * ∑ i, t i * v a i
          = ∑ a, ∑ i, (νt : Measure α).real {a} * (t i * v a i) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.mul_sum]
      _ = ∑ i, ∑ a, (νt : Measure α).real {a} * (t i * v a i) := by
            rw [Finset.sum_comm]
      _ = ∑ i, t i * ∑ a, (νt : Measure α).real {a} * v a i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            calc
              ∑ a, (νt : Measure α).real {a} * (t i * v a i)
                  = ∑ a, t i * ((νt : Measure α).real {a} * v a i) := by
                      refine Finset.sum_congr rfl fun a _ ↦ ?_
                      ring
              _ = t i * ∑ a, (νt : Measure α).real {a} * v a i := by
                    rw [Finset.mul_sum]
      _ = ∑ i, t i * finiteAlphabetFirstMoment v νt i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hCoord :
                ∑ a, (νt : Measure α).real {a} * v a i = finiteAlphabetFirstMoment v νt i := by
              rw [finiteAlphabetFirstMoment]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [ProbabilityMeasure.measureReal_eq_coe_coeFn (ν := νt) ({a} : Set α)]
            rw [hCoord]
  have hLogMgf :
      Real.log (∫ a, Real.exp (f a) ∂(μ : Measure α)) =
        finiteAlphabetLogMGF μ v t := by
    rw [MeasureTheory.integral_fintype (μ := (μ : Measure α)) (f := fun a ↦ Real.exp (f a))
      hExpμ]
    have hMass :
        ∀ a : α, (μ : Measure α).real {a} = (((μ {a} : NNReal) : ℝ)) := by
      intro a
      exact ProbabilityMeasure.measureReal_eq_coe_coeFn μ {a}
    have hSumMass :
        ∑ a, (μ : Measure α).real {a} * Real.exp (f a) =
          ∑ a, (((μ {a} : NNReal) : ℝ)) * Real.exp (f a) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hMass a]
    calc
      Real.log (∑ a, (μ : Measure α).real {a} * Real.exp (f a))
          = Real.log (∑ a, (((μ {a} : NNReal) : ℝ)) * Real.exp (f a)) := by
              rw [hSumMass]
      _ = finiteAlphabetLogMGF μ v t := by
            simp [f, finiteAlphabetLogMGF]
  have hSelf :
      ∫ a, MeasureTheory.llr (νt : Measure α) ((μ : Measure α).tilted f) a
          ∂(νt : Measure α) = 0 := by
    change ∫ a, MeasureTheory.llr (νt : Measure α) (νt : Measure α) a ∂(νt : Measure α) = 0
    rw [MeasureTheory.integral_congr_ae (MeasureTheory.llr_self (νt : Measure α))]
    simp
  have hLlr :
      ∫ a, MeasureTheory.llr (νt : Measure α) (μ : Measure α) a ∂(νt : Measure α) =
        ∫ a, f a ∂(νt : Measure α) - Real.log (∫ a, Real.exp (f a) ∂(μ : Measure α)) := by
    have hTilt :=
      MeasureTheory.integral_llr_tilted_right
        (μ := (νt : Measure α)) (ν := (μ : Measure α)) (f := f)
        hνtAc Integrable.of_finite hExpμ Integrable.of_finite
    -- compare `ν_t` with its own tilt; the left-hand side vanishes, leaving the
    -- exact affine-gap identity for `KL(ν_t | μ)`.
    linarith
  calc
    (InformationTheory.klDiv (νt : Measure α) (μ : Measure α)).toReal
        = ∫ a, MeasureTheory.llr (νt : Measure α) (μ : Measure α) a ∂(νt : Measure α) := by
            rw [InformationTheory.toReal_klDiv_of_measure_eq hνtAc hUniv]
    _ = ∫ a, f a ∂(νt : Measure α) - Real.log (∫ a, Real.exp (f a) ∂(μ : Measure α)) := hLlr
    _ = (∑ i, t i * finiteAlphabetFirstMoment v νt i) -
          finiteAlphabetLogMGF μ v t := by
          rw [hMoment, hLogMgf]

/-- On the effective support hull, the contracted Sanov rate is bounded
above by the Legendre-transform rate function. -/
private theorem finiteAlphabetSanovRate_le_legendreRate_of_memSupportHull {α : Type v}
    [MeasurableSpace α] [MeasurableSingletonClass α] {d : ℕ} [Fintype α]
    (μ : ProbabilityMeasure α) (v : α → Fin d → ℝ) {x : Fin d → ℝ}
    (hx : x ∈ finiteAlphabetSupportHull μ v) :
    finiteAlphabetSanovRate μ v x ≤ finiteAlphabetLegendreRate μ v x := by
  have hRateNeTop :
      finiteAlphabetSanovRate μ v x ≠ ⊤ :=
    finiteAlphabetSanovRate_ne_top_of_memSupportHull (μ := μ) (v := v) hx
  have hLegLe :
      finiteAlphabetLegendreRate μ v x ≤ finiteAlphabetSanovRate μ v x :=
    finiteAlphabetLegendreRate_le_sanovRate (μ := μ) (v := v) (x := x)
  have hLegNeTop :
      finiteAlphabetLegendreRate μ v x ≠ ⊤ :=
    ne_top_of_le_ne_top hRateNeTop hLegLe
  have hConvex :=
    convexOn_finiteAlphabetSanovRateReal_supportHull (μ := μ) (v := v)
  have hLsc :=
    lowerSemicontinuousOn_finiteAlphabetSanovRateReal_supportHull (μ := μ) (v := v)
  by_contra hNotLe
  have hRealLt :
      (finiteAlphabetLegendreRate μ v x).toReal <
        (finiteAlphabetSanovRate μ v x).toReal := by
    have hNotReal :
        ¬ (finiteAlphabetSanovRate μ v x).toReal ≤
            (finiteAlphabetLegendreRate μ v x).toReal := by
      intro hRealLe
      apply hNotLe
      rw [← ENNReal.ofReal_toReal hRateNeTop, ← ENNReal.ofReal_toReal hLegNeTop]
      exact ENNReal.ofReal_le_ofReal hRealLe
    exact lt_of_not_ge hNotReal
  let r : ℝ :=
    ((finiteAlphabetSanovRate μ v x).toReal +
      (finiteAlphabetLegendreRate μ v x).toReal) / 2
  have hrLt :
      r < (finiteAlphabetSanovRate μ v x).toReal := by
    dsimp [r]
    linarith
  have hLegLtR : (finiteAlphabetLegendreRate μ v x).toReal < r := by
    dsimp [r]
    linarith
  have hrPos : 0 < r := by
    linarith [ENNReal.toReal_nonneg (a := finiteAlphabetLegendreRate μ v x), hLegLtR]
  obtain ⟨l, c, hlower, hlx⟩ :=
    hConvex.exists_affine_le_of_lt (𝕜 := ℝ) (x := x) (a := r) hx hrLt
      (finiteAlphabetSupportHull_isClosed (μ := μ) (v := v)) hLsc
  let t : Fin d → ℝ := fun i ↦ l (fun j : Fin d ↦ if i = j then 1 else 0)
  have hLinear (y : Fin d → ℝ) : l y = ∑ i, y i * t i := by
    simpa [t, smul_eq_mul] using (LinearMap.pi_apply_eq_sum_univ (f := l.toLinearMap) y)
  have hAffineLower :
      ∀ y ∈ finiteAlphabetSupportHull μ v,
        (∑ i, t i * y i) + c ≤ (finiteAlphabetSanovRate μ v y).toReal := by
    intro y hy
    have hy' := hlower ⟨y, hy⟩
    simpa [hLinear y, mul_comm] using hy'
  have hAtX : r = (∑ i, t i * x i) + c := by
    have hlx' : (∑ i, x i * t i) + c = r := by
      simpa [hLinear x] using hlx
    simpa [mul_comm] using hlx'.symm
  let f : α → ℝ := fun a ↦ ∑ i, t i * v a i
  let νt : ProbabilityMeasure α :=
    ⟨(μ : Measure α).tilted f, MeasureTheory.isProbabilityMeasure_tilted (Integrable.of_finite)⟩
  have hνtAc : (νt : Measure α) ≪ (μ : Measure α) := by
    dsimp [νt]
    exact MeasureTheory.tilted_absolutelyContinuous (μ := (μ : Measure α)) f
  have hνtHull :
      finiteAlphabetFirstMoment v νt ∈ finiteAlphabetSupportHull μ v :=
    finiteAlphabetFirstMoment_memSupportHull_of_absolutelyContinuous
      (μ := μ) (ν := νt) (v := v) hνtAc
  have hνtFiber :
      νt ∈ finiteAlphabetMomentFiber v (finiteAlphabetFirstMoment v νt) := by
    simp [finiteAlphabetMomentFiber]
  have hRateAtTilt :
      finiteAlphabetSanovRate μ v (finiteAlphabetFirstMoment v νt) ≤
        InformationTheory.klDiv (νt : Measure α) (μ : Measure α) := by
    rw [finiteAlphabetSanovRate]
    exact sInf_le ⟨νt, hνtFiber, rfl⟩
  have hRateAtTiltNeTop :
      finiteAlphabetSanovRate μ v (finiteAlphabetFirstMoment v νt) ≠ ⊤ :=
    finiteAlphabetSanovRate_ne_top_of_memSupportHull (μ := μ) (v := v) hνtHull
  have hKlAtTiltNeTop :
      InformationTheory.klDiv (νt : Measure α) (μ : Measure α) ≠ ⊤ :=
    InformationTheory.klDiv_ne_top_iff.mpr ⟨hνtAc, Integrable.of_finite⟩
  have hRateAtTiltReal :
      (finiteAlphabetSanovRate μ v (finiteAlphabetFirstMoment v νt)).toReal ≤
        (InformationTheory.klDiv (νt : Measure α) (μ : Measure α)).toReal := by
    exact (ENNReal.toReal_le_toReal hRateAtTiltNeTop hKlAtTiltNeTop).2 hRateAtTilt
  have hAffineAtTilt :
      (∑ i, t i * finiteAlphabetFirstMoment v νt i) + c ≤
        (finiteAlphabetSanovRate μ v (finiteAlphabetFirstMoment v νt)).toReal :=
    hAffineLower (finiteAlphabetFirstMoment v νt) hνtHull
  have hTiltEq :=
    finiteAlphabetTiltedKlDivToReal_eq_affineGap (μ := μ) (v := v) (t := t)
  have hConst :
      c ≤ -finiteAlphabetLogMGF μ v t := by
    -- evaluate the affine minorant at the exponentially tilted law `ν_t`; the
    -- exact tilted-law KL identity turns the generic fiber bound into a bound on the constant
    -- term of the affine minorant.
    linarith [hAffineAtTilt, hRateAtTiltReal, hTiltEq]
  have hWitnessLe :
      r ≤ (∑ i, t i * x i) - finiteAlphabetLogMGF μ v t := by
    linarith [hAtX, hConst]
  have hWitnessENN :
      ENNReal.ofReal ((∑ i, t i * x i) - finiteAlphabetLogMGF μ v t) ≤
        finiteAlphabetLegendreRate μ v x := by
    rw [finiteAlphabetLegendreRate_def]
    exact EReal.toENNReal_le_toENNReal <|
      show ((((∑ i, t i * x i) - finiteAlphabetLogMGF μ v t : ℝ) : EReal)) ≤
          sSup
            (Set.range fun s : Fin d → ℝ ↦
              (((∑ i, s i * x i) - finiteAlphabetLogMGF μ v s : ℝ) :
                EReal)) from
        le_sSup (Set.mem_range_self t)
  have hrLeLeg :
      r ≤ (finiteAlphabetLegendreRate μ v x).toReal := by
    have hOfReal :
        ENNReal.ofReal r ≤ finiteAlphabetLegendreRate μ v x := by
      exact (ENNReal.ofReal_le_ofReal hWitnessLe).trans hWitnessENN
    exact (ENNReal.ofReal_le_iff_le_toReal hLegNeTop).1 hOfReal
  exact (not_lt_of_ge hrLeLeg) hLegLtR

/-- The contracted Sanov rate agrees with the
Legendre-transform rate function. -/
theorem finiteAlphabetSanovRate_eq_legendreRate {α : Type v}
    [MeasurableSpace α] [MeasurableSingletonClass α] {d : ℕ} [Fintype α]
    (μ : ProbabilityMeasure α) (v : α → Fin d → ℝ) (x : Fin d → ℝ) :
    finiteAlphabetSanovRate μ v x = finiteAlphabetLegendreRate μ v x := by
  by_cases hxHull : x ∈ finiteAlphabetSupportHull μ v
  · have hEasy :
        finiteAlphabetLegendreRate μ v x ≤ finiteAlphabetSanovRate μ v x :=
      finiteAlphabetLegendreRate_le_sanovRate (μ := μ) (v := v) (x := x)
    have hHard :
        finiteAlphabetSanovRate μ v x ≤ finiteAlphabetLegendreRate μ v x :=
      finiteAlphabetSanovRate_le_legendreRate_of_memSupportHull
        (μ := μ) (v := v) hxHull
    exact le_antisymm hHard hEasy
  · -- outside the effective support hull, the Legendre transform already equals
    -- `⊤`; the easy inequality `Λ* ≤ I` therefore forces the contracted Sanov rate to be `⊤`.
    have hLegendre :
        finiteAlphabetLegendreRate μ v x = ⊤ :=
      finiteAlphabetLegendreRate_eq_top_of_not_memSupportHull
        (μ := μ) (v := v) hxHull
    have hEasy :
        finiteAlphabetLegendreRate μ v x ≤ finiteAlphabetSanovRate μ v x :=
      finiteAlphabetLegendreRate_le_sanovRate (μ := μ) (v := v) (x := x)
    have hSanov :
        finiteAlphabetSanovRate μ v x = ⊤ := by
      rw [hLegendre] at hEasy
      exact le_antisymm le_top hEasy
    simp [hSanov, hLegendre]

end ProbabilityTheory

/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.Morse.Defs
import ReasLib.Geometry.DifferentialGeometry.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Sign.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Real
import Mathlib.LinearAlgebra.QuadraticForm.Signature

open scoped Filter Interval Topology


namespace DifferentialGeometry.Topology.Morse

open Filter QuadraticForm
open MeasureTheory
open DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def morseNormalFormWeights (morseIndex : ℕ) : Fin (Module.finrank ℝ E) → ℝ :=
  fun i => if (i : ℕ) < morseIndex then -1 else 1

theorem chartHessian_weightedSumSquares_normalForm (g : E → ℝ)
    (hnd : (QuadraticMap.associated (R := ℝ) (chartHessian g)).SeparatingLeft) :
    ∃ w : Fin (Module.finrank ℝ E) → ℝ,
      (∀ i, w i = -1 ∨ w i = 1) ∧
        QuadraticMap.Equivalent (chartHessian g) (QuadraticMap.weightedSumSquares ℝ w) ∧
          {i : Fin (Module.finrank ℝ E) | w i < 0}.ncard = sigNeg (chartHessian g) := by
  rcases QuadraticForm.equivalent_one_neg_one_weighted_sum_squared (chartHessian g) hnd with
    ⟨w, hw, hEq⟩
  refine ⟨w, hw, hEq, ?_⟩
  exact (QuadraticForm.sigNeg_of_equiv_weightedSumSquares hEq).symm

section Completion

variable {n : ℕ}

abbrev MorseModel (n : ℕ) : Type :=
  Fin n → ℝ

def morseTail (x : MorseModel (n + 1)) : MorseModel n :=
  fun i => x i.succ

def morseHead (x : MorseModel (n + 1)) : ℝ :=
  x 0

def morseCons (h : ℝ) (t : MorseModel n) : MorseModel (n + 1) :=
  Fin.cons h t

def morseE0 : MorseModel (n + 1) :=
  Fin.cons (1 : ℝ) 0

def morseZeroTail : MorseModel (n + 1) :=
  Fin.cons (0 : ℝ) 0

theorem morseCons_head (h : ℝ) (t : MorseModel n) :
    morseHead (morseCons h t) = h := by
  simp [morseHead, morseCons]

theorem morseCons_tail (h : ℝ) (t : MorseModel n) :
    morseTail (morseCons h t) = t := by
  funext i
  simp [morseTail, morseCons]

theorem morse_cons_decompose (x : MorseModel (n + 1)) :
    x = morseCons (morseHead x) (morseTail x) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [morseHead, morseCons]
  | succ j => simp [morseTail, morseCons]

theorem morseCons_eq_smul_add (h : ℝ) (t : MorseModel n) :
    morseCons h t = h • morseE0 + morseCons (0 : ℝ) t := by
  funext i
  cases i using Fin.cases with
  | zero => simp [morseE0, morseCons]
  | succ j => simp [morseE0, morseCons]

theorem morseCons_add (h₁ h₂ : ℝ) (t₁ t₂ : MorseModel n) :
    morseCons (h₁ + h₂) (t₁ + t₂) = morseCons h₁ t₁ + morseCons h₂ t₂ := by
  funext i
  cases i using Fin.cases with
  | zero => simp [morseCons]
  | succ j => simp [morseCons]

@[simp] theorem morseCons_zero_add (t₁ t₂ : MorseModel n) :
    morseCons (0 : ℝ) (t₁ + t₂) = morseCons (0 : ℝ) t₁ + morseCons (0 : ℝ) t₂ := by
  funext i
  cases i using Fin.cases with
  | zero => simp [morseCons]
  | succ j => simp [morseCons]

@[simp] theorem morseCons_zero_smul (c : ℝ) (t : MorseModel n) :
    morseCons (0 : ℝ) (c • t) = c • morseCons (0 : ℝ) t := by
  funext i
  cases i using Fin.cases with
  | zero => simp [morseCons]
  | succ j => simp [morseCons]

@[simp] theorem morseCons_smul (c : ℝ) (h : ℝ) (t : MorseModel n) :
    morseCons (c * h) (c • t) = c • morseCons h t := by
  funext i
  cases i using Fin.cases with
  | zero => simp [morseCons]
  | succ j => simp [morseCons]

noncomputable def morsePivot (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (x : MorseModel (n + 1)) : ℝ :=
  a x morseE0 morseE0

noncomputable def morseComplete (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (x : MorseModel (n + 1)) : ℝ :=
  morseHead x + a x morseE0 (morseCons (0 : ℝ) (morseTail x)) / morsePivot a x

theorem morse_bilinear_expand
    (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (x : MorseModel (n + 1)) (h : ℝ) (t : MorseModel n) :
    a x (h • morseE0 + morseCons (0 : ℝ) t) (h • morseE0 + morseCons (0 : ℝ) t) =
      h ^ 2 * a x morseE0 morseE0 +
        h * a x morseE0 (morseCons (0 : ℝ) t) +
        h * a x (morseCons (0 : ℝ) t) morseE0 +
        a x (morseCons (0 : ℝ) t) (morseCons (0 : ℝ) t) := by
  simp [map_add, map_smul]
  ring

theorem morse_complete_square
    (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (hsym : ∀ x y z, a x y z = a x z y) (x : MorseModel (n + 1))
    (hpiv : morsePivot a x ≠ 0) :
    a x x x =
      morsePivot a x * (morseComplete a x) ^ 2 +
        a x (morseCons (0 : ℝ) (morseTail x)) (morseCons (0 : ℝ) (morseTail x)) -
          a x (morseCons (0 : ℝ) (morseTail x)) morseE0 *
            a x morseE0 (morseCons (0 : ℝ) (morseTail x)) / morsePivot a x := by
  calc
    a x x x = a x (morseCons (morseHead x) (morseTail x)) (morseCons (morseHead x) (morseTail x)) := by
      exact congrArg (fun y => a x y y) (morse_cons_decompose x)
    _ = (morseHead x) ^ 2 * a x morseE0 morseE0 +
          morseHead x * a x morseE0 (morseCons (0 : ℝ) (morseTail x)) +
          morseHead x * a x (morseCons (0 : ℝ) (morseTail x)) morseE0 +
          a x (morseCons (0 : ℝ) (morseTail x)) (morseCons (0 : ℝ) (morseTail x)) := by
      rw [morseCons_eq_smul_add (morseHead x) (morseTail x)]
      rw [morse_bilinear_expand]
    _ = morsePivot a x * (morseComplete a x) ^ 2 +
          a x (morseCons (0 : ℝ) (morseTail x)) (morseCons (0 : ℝ) (morseTail x)) -
            a x (morseCons (0 : ℝ) (morseTail x)) morseE0 *
              a x morseE0 (morseCons (0 : ℝ) (morseTail x)) / morsePivot a x := by
      dsimp [morsePivot, morseComplete, morseHead]
      have hpiv' : a x morseE0 morseE0 ≠ 0 := by
        simpa [morsePivot] using hpiv
      field_simp [hpiv']
      have hcross : a x (morseCons (0 : ℝ) (morseTail x)) morseE0 =
          a x morseE0 (morseCons (0 : ℝ) (morseTail x)) :=
        hsym x (morseCons (0 : ℝ) (morseTail x)) morseE0
      rw [hcross]
      ring

noncomputable def morseCompletionMap
    (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (x : MorseModel (n + 1)) : MorseModel (n + 1) :=
  morseCons (Real.sqrt |morsePivot a x| * morseComplete a x) (morseTail x)

theorem morseHead_completionMap
    (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (x : MorseModel (n + 1)) :
    morseHead (morseCompletionMap a x) = Real.sqrt |morsePivot a x| * morseComplete a x := by
  simp [morseCompletionMap, morseHead, morseCons]

theorem morseTail_completionMap
    (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (x : MorseModel (n + 1)) :
    morseTail (morseCompletionMap a x) = morseTail x := by
  funext i
  simp [morseCompletionMap, morseTail, morseCons]

theorem morse_sqrt_square (p c : ℝ) :
    (Real.sqrt |p| * c) ^ 2 = |p| * c ^ 2 := by
  calc
    (Real.sqrt |p| * c) ^ 2 = (Real.sqrt |p|) ^ 2 * c ^ 2 := by ring
    _ = |p| * c ^ 2 := by simp

theorem morse_sign_sqrt_square (p c : ℝ) :
    SignType.sign p * (Real.sqrt |p| * c) ^ 2 = p * c ^ 2 := by
  rw [morse_sqrt_square, ← mul_assoc, sign_mul_abs p]

theorem morse_complete_square_sqrt
    (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (hsym : ∀ x y z, a x y z = a x z y) (x : MorseModel (n + 1))
    (hpiv : morsePivot a x ≠ 0) :
    a x x x =
      SignType.sign (morsePivot a x) * (morseHead (morseCompletionMap a x)) ^ 2 +
        a x (morseCons (0 : ℝ) (morseTail x)) (morseCons (0 : ℝ) (morseTail x)) -
          a x (morseCons (0 : ℝ) (morseTail x)) morseE0 *
            a x morseE0 (morseCons (0 : ℝ) (morseTail x)) / morsePivot a x := by
  rw [morse_complete_square a hsym x hpiv]
  rw [morseHead_completionMap]
  rw [morse_sign_sqrt_square]

noncomputable def morseReducedInner
    (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (x : MorseModel (n + 1)) (v : MorseModel n) : MorseModel n →ₗ[ℝ] ℝ :=
  { toFun := fun w =>
      a x (morseCons (0 : ℝ) v) (morseCons (0 : ℝ) w) -
        a x (morseCons (0 : ℝ) v) morseE0 *
          a x morseE0 (morseCons (0 : ℝ) w) / morsePivot a x
    map_add' := by
      intro w₁ w₂
      simp [map_add]
      ring
    map_smul' := by
      intro c w
      simp [map_smul]
      ring }

noncomputable def morseReducedFamily
    (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (x : MorseModel (n + 1)) : LinearMap.BilinForm ℝ (MorseModel n) :=
  { toFun := fun v => morseReducedInner a x v
    map_add' := by
      intro v₁ v₂
      apply LinearMap.ext
      intro w
      rw [LinearMap.add_apply]
      simp [morseReducedInner, map_add]
      ring
    map_smul' := by
      intro c v
      apply LinearMap.ext
      intro w
      simp [morseReducedInner, map_smul]
      ring }

theorem morseReducedFamily_apply
    (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (x : MorseModel (n + 1)) (v w : MorseModel n) :
    morseReducedFamily a x v w =
      a x (morseCons (0 : ℝ) v) (morseCons (0 : ℝ) w) -
        a x (morseCons (0 : ℝ) v) morseE0 *
          a x morseE0 (morseCons (0 : ℝ) w) / morsePivot a x := by
  rfl

theorem morseReducedFamily_sym (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (hsym : ∀ x y z, a x y z = a x z y) (x : MorseModel (n + 1)) (v w : MorseModel n) :
    morseReducedFamily a x v w = morseReducedFamily a x w v := by
  rw [morseReducedFamily_apply, morseReducedFamily_apply]
  rw [hsym x (morseCons (0 : ℝ) v) (morseCons (0 : ℝ) w)]
  rw [hsym x (morseCons (0 : ℝ) v) morseE0]
  rw [hsym x morseE0 (morseCons (0 : ℝ) w)]
  ring

theorem morseHead_add (v w : MorseModel (n + 1)) :
    morseHead (v + w) = morseHead v + morseHead w := by
  simp [morseHead]

theorem morseTail_add (v w : MorseModel (n + 1)) :
    morseTail (v + w) = morseTail v + morseTail w := by
  funext i
  rfl

theorem morseHead_smul (c : ℝ) (v : MorseModel (n + 1)) :
    morseHead (c • v) = c * morseHead v := by
  simp [morseHead]

theorem morseTail_smul (c : ℝ) (v : MorseModel (n + 1)) :
    morseTail (c • v) = c • morseTail v := by
  funext i
  rfl

noncomputable def morseCompletionDerivMap
    (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (d' : MorseModel (n + 1) →L[ℝ] ℝ) (v : MorseModel (n + 1)) : MorseModel (n + 1) :=
  morseCons (Real.sqrt |morsePivot a 0| * (morseHead v + d' v / morsePivot a 0)) (morseTail v)

noncomputable def morseCompletionDeriv
    (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (d' : MorseModel (n + 1) →L[ℝ] ℝ) : MorseModel (n + 1) →ₗ[ℝ] MorseModel (n + 1) :=
  { toFun := morseCompletionDerivMap a d'
    map_add' := by
      intro v w
      dsimp [morseCompletionDerivMap]
      rw [morseHead_add, morseTail_add, map_add]
      have hhead :
          Real.sqrt |morsePivot a 0| * (morseHead v + morseHead w + (d' v + d' w) / morsePivot a 0) =
            Real.sqrt |morsePivot a 0| * (morseHead v + d' v / morsePivot a 0) +
              Real.sqrt |morsePivot a 0| * (morseHead w + d' w / morsePivot a 0) := by
        rw [add_div]
        ring
      rw [hhead]
      rw [morseCons_add]
    map_smul' := by
      intro c v
      dsimp [morseCompletionDerivMap]
      rw [morseHead_smul, morseTail_smul, map_smul]
      have hhead : Real.sqrt |morsePivot a 0| * (c * morseHead v + (c • d' v) / morsePivot a 0) =
          c * (Real.sqrt |morsePivot a 0| * (morseHead v + d' v / morsePivot a 0)) := by
        rw [smul_eq_mul]
        ring
      rw [hhead]
      funext i
      cases i using Fin.cases with
      | zero => simp [morseCons]
      | succ j => simp [morseCons]
      }

theorem morseHead_completionDeriv (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (d' : MorseModel (n + 1) →L[ℝ] ℝ) (v : MorseModel (n + 1)) :
    morseHead (morseCompletionDeriv a d' v) =
      Real.sqrt |morsePivot a 0| * (morseHead v + d' v / morsePivot a 0) := by
  simp [morseCompletionDeriv, morseCompletionDerivMap, morseHead, morseCons]

theorem morseTail_completionDeriv (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (d' : MorseModel (n + 1) →L[ℝ] ℝ) (v : MorseModel (n + 1)) :
    morseTail (morseCompletionDeriv a d' v) = morseTail v := by
  funext i
  simp [morseCompletionDeriv, morseCompletionDerivMap, morseTail, morseCons]

theorem apply_eq_apply_morseCons_tail_of_apply_morseE0_eq_zero (d' : MorseModel (n + 1) →L[ℝ] ℝ) (hd₀ : d' morseE0 = 0)
    (v : MorseModel (n + 1)) :
    d' v = d' (morseCons (0 : ℝ) (morseTail v)) := by
  conv_lhs =>
    rw [morse_cons_decompose v, morseCons_eq_smul_add]
  rw [map_add, map_smul, hd₀, smul_eq_mul, mul_zero, zero_add]

theorem morseCompletionDeriv_injective (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (d' : MorseModel (n + 1) →L[ℝ] ℝ) (hpiv : morsePivot a 0 ≠ 0) (hd₀ : d' morseE0 = 0) :
    Function.Injective (morseCompletionDeriv a d') := by
  intro v w h
  have hhead : Real.sqrt |morsePivot a 0| * (morseHead v + d' v / morsePivot a 0) =
      Real.sqrt |morsePivot a 0| * (morseHead w + d' w / morsePivot a 0) := by
    have := congrArg morseHead h
    rw [morseHead_completionDeriv, morseHead_completionDeriv] at this
    exact this
  have htail : morseTail v = morseTail w := by
    have := congrArg morseTail h
    rw [morseTail_completionDeriv, morseTail_completionDeriv] at this
    exact this
  have hsq : Real.sqrt |morsePivot a 0| ≠ 0 := by
    exact (Real.sqrt_pos.2 (abs_pos.mpr hpiv)).ne'
  have hmain : morseHead v + d' v / morsePivot a 0 = morseHead w + d' w / morsePivot a 0 := by
    exact (mul_left_cancel₀ hsq hhead)
  have hdv : d' v = d' (morseCons (0 : ℝ) (morseTail v)) := apply_eq_apply_morseCons_tail_of_apply_morseE0_eq_zero d' hd₀ v
  have hdw : d' w = d' (morseCons (0 : ℝ) (morseTail w)) := apply_eq_apply_morseCons_tail_of_apply_morseE0_eq_zero d' hd₀ w
  have hd'eq : d' v = d' w := by
    rw [hdv, hdw, htail]
  have hh : morseHead v = morseHead w := by
    rw [hd'eq] at hmain
    linarith
  rw [morse_cons_decompose v, morse_cons_decompose w]
  rw [hh, htail]

theorem morseCompletionDeriv_surjective (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (d' : MorseModel (n + 1) →L[ℝ] ℝ) (hpiv : morsePivot a 0 ≠ 0) (hd₀ : d' morseE0 = 0) :
    Function.Surjective (morseCompletionDeriv a d') := by
  intro y
  let s : ℝ := Real.sqrt |morsePivot a 0|
  have hsq : s ≠ 0 := by
    exact (Real.sqrt_pos.2 (abs_pos.mpr hpiv)).ne'
  let v : MorseModel (n + 1) :=
    morseCons (morseHead y / s - d' (morseCons (0 : ℝ) (morseTail y)) / morsePivot a 0) (morseTail y)
  refine ⟨v, ?_⟩
  have hd' : d' v = d' (morseCons (0 : ℝ) (morseTail y)) := by
    have hsplit : v =
        (morseHead y / s - d' (morseCons (0 : ℝ) (morseTail y)) / morsePivot a 0) • morseE0 +
          morseCons (0 : ℝ) (morseTail y) := by
      rw [← morseCons_eq_smul_add (morseHead y / s - d' (morseCons (0 : ℝ) (morseTail y)) / morsePivot a 0)
        (morseTail y)]
    rw [hsplit]
    simp [map_add, map_smul, hd₀, smul_eq_mul]
  have hmv : morseHead v =
      morseHead y / s - d' (morseCons (0 : ℝ) (morseTail y)) / morsePivot a 0 := by
    simp [v, morseHead, morseCons]
  funext i
  cases i using Fin.cases with
  | zero =>
      change morseHead (morseCompletionDeriv a d' v) = y (0 : Fin (n + 1))
      rw [morseHead_completionDeriv, hd', hmv]
      field_simp [hsq, hpiv]
      simp [s, morseHead]
      ring_nf
  | succ j =>
      simp [morseCompletionDeriv, morseCompletionDerivMap, v, morseCons, morseTail]

theorem morseComplete_zero (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1))) :
    morseComplete a 0 = 0 := by
  have hz : a 0 morseE0 (morseCons (0 : ℝ) (morseTail (0 : MorseModel (n + 1)))) = 0 := by
    have hz' : morseCons (0 : ℝ) (morseTail (0 : MorseModel (n + 1))) = 0 := by
      funext i
      cases i using Fin.cases <;> simp [morseCons, morseTail]
    rw [hz']
    exact map_zero (a 0 morseE0)
  simp [morseComplete, morseHead, hz]

noncomputable def morseHeadProj : MorseModel (n + 1) →L[ℝ] ℝ :=
  (LinearMap.proj (0 : Fin (n + 1))).toContinuousLinearMap

theorem hasFDerivAt_morseHead : HasFDerivAt (fun x : MorseModel (n + 1) => morseHead x)
    morseHeadProj 0 := by
  simpa [morseHead, morseHeadProj] using
    (morseHeadProj.hasFDerivAt)

noncomputable def morseSqrtDeriv (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (p' : MorseModel (n + 1) →L[ℝ] ℝ) : MorseModel (n + 1) →L[ℝ] ℝ :=
  ((1 : ℝ →L[ℝ] ℝ).smulRight (1 / (2 * Real.sqrt |morsePivot a 0|))).comp
    (((1 : ℝ →L[ℝ] ℝ).smulRight (SignType.sign (morsePivot a 0) : ℝ)).comp p')

theorem hasFDerivAt_sqrt_abs_morsePivot
    (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (p' : MorseModel (n + 1) →L[ℝ] ℝ) (hs : HasFDerivAt (fun x => morsePivot a x) p' 0)
    (hpiv : morsePivot a 0 ≠ 0) :
    HasFDerivAt (fun x => Real.sqrt |morsePivot a x|) (morseSqrtDeriv a p') 0 := by
  have habs : HasFDerivAt (|·|) ((1 : ℝ →L[ℝ] ℝ).smulRight (SignType.sign (morsePivot a 0)))
      (morsePivot a 0) := by
    exact hasDerivAt_iff_hasFDerivAt.mpr (hasDerivAt_abs hpiv)
  have hsqrt : HasFDerivAt (Real.sqrt)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (1 / (2 * Real.sqrt |morsePivot a 0|))) |morsePivot a 0| := by
    exact hasDerivAt_iff_hasFDerivAt.mpr (Real.hasDerivAt_sqrt (abs_pos.mpr hpiv).ne')
  have hinner : HasFDerivAt (fun x => |morsePivot a x|)
      (((1 : ℝ →L[ℝ] ℝ).smulRight (SignType.sign (morsePivot a 0) : ℝ)).comp p') 0 :=
    HasFDerivAt.comp 0 (hg := habs) (hf := hs)
  have hcomp : HasFDerivAt (fun x => Real.sqrt (|morsePivot a x|))
      (((1 : ℝ →L[ℝ] ℝ).smulRight (1 / (2 * Real.sqrt |morsePivot a 0|))).comp
        (((1 : ℝ →L[ℝ] ℝ).smulRight (SignType.sign (morsePivot a 0) : ℝ)).comp p')) 0 :=
    HasFDerivAt.comp 0 (hg := hsqrt) (hf := hinner)
  simpa [morseSqrtDeriv, Function.comp_def] using hcomp

noncomputable def morseCompleteDeriv
    (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (d' : MorseModel (n + 1) →L[ℝ] ℝ) : MorseModel (n + 1) →L[ℝ] ℝ :=
  morseHeadProj + (morsePivot a 0)⁻¹ • d'

theorem hasFDerivAt_morseComplete
    (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (p' d' : MorseModel (n + 1) →L[ℝ] ℝ)
    (hs : HasFDerivAt (fun x => morsePivot a x) p' 0)
    (hd : HasFDerivAt (fun x => a x morseE0 (morseCons (0 : ℝ) (morseTail x))) d' 0)
    (hpiv : morsePivot a 0 ≠ 0) :
    HasFDerivAt (morseComplete a) (morseCompleteDeriv a d') 0 := by
  have hinvDeriv : HasFDerivAt (fun x => (morsePivot a x)⁻¹)
      (((1 : ℝ →L[ℝ] ℝ).smulRight (-(morsePivot a 0 ^ 2)⁻¹)).comp p') 0 := by
    have hinvAt : HasFDerivAt (fun y : ℝ => y⁻¹)
        ((1 : ℝ →L[ℝ] ℝ).smulRight (-(morsePivot a 0 ^ 2)⁻¹)) (morsePivot a 0) := by
      exact hasDerivAt_iff_hasFDerivAt.mpr (hasDerivAt_inv hpiv)
    exact HasFDerivAt.comp 0 (hg := hinvAt) (hf := hs)
  have hnum0 : a 0 morseE0 (morseCons (0 : ℝ) (morseTail (0 : MorseModel (n + 1)))) = 0 := by
    have hz : morseCons (0 : ℝ) (morseTail (0 : MorseModel (n + 1))) = 0 := by
      funext i
      cases i using Fin.cases <;> simp [morseCons, morseTail]
    rw [hz]
    exact map_zero (a 0 morseE0)
  have hmul : HasFDerivAt
      (fun x => a x morseE0 (morseCons (0 : ℝ) (morseTail x)) * (morsePivot a x)⁻¹)
      ((morsePivot a 0)⁻¹ • d') 0 := by
    have hmul' : HasFDerivAt
        (fun x => a x morseE0 (morseCons (0 : ℝ) (morseTail x)) * (morsePivot a x)⁻¹)
        ((a 0 morseE0 (morseCons (0 : ℝ) (morseTail (0 : MorseModel (n + 1))))) •
            (((1 : ℝ →L[ℝ] ℝ).smulRight (-(morsePivot a 0 ^ 2)⁻¹)).comp p') +
          (morsePivot a 0)⁻¹ • d') 0 :=
      HasFDerivAt.mul hd hinvDeriv
    have hdeq : ((a 0 morseE0 (morseCons (0 : ℝ) (morseTail (0 : MorseModel (n + 1))))) •
            (((1 : ℝ →L[ℝ] ℝ).smulRight (-(morsePivot a 0 ^ 2)⁻¹)).comp p') +
          (morsePivot a 0)⁻¹ • d') = ((morsePivot a 0)⁻¹ • d') := by
      ext v
      simp [hnum0]
    simpa [hdeq] using hmul'
  have hsum : HasFDerivAt
      (fun x => morseHead x + a x morseE0 (morseCons (0 : ℝ) (morseTail x)) / morsePivot a x)
      (morseCompleteDeriv a d') 0 := by
    have hdiv : HasFDerivAt
        (fun x => a x morseE0 (morseCons (0 : ℝ) (morseTail x)) / morsePivot a x)
        ((morsePivot a 0)⁻¹ • d') 0 := by
      simpa [div_eq_mul_inv] using hmul
    have hadd : HasFDerivAt
        (fun x => morseHead x + a x morseE0 (morseCons (0 : ℝ) (morseTail x)) / morsePivot a x)
        (morseHeadProj + (morsePivot a 0)⁻¹ • d') 0 :=
      HasFDerivAt.add hasFDerivAt_morseHead hdiv
    simpa [morseCompleteDeriv] using hadd
  change HasFDerivAt
    (fun x => morseHead x + a x morseE0 (morseCons (0 : ℝ) (morseTail x)) / morsePivot a x)
    (morseCompleteDeriv a d') 0
  exact hsum

noncomputable def morseConsLinear : (ℝ × MorseModel n) →ₗ[ℝ] MorseModel (n + 1) :=
  { toFun := fun p => morseCons p.1 p.2
    map_add' := by
      intro p q
      exact morseCons_add p.1 q.1 p.2 q.2
    map_smul' := by
      intro c p
      simp [morseCons_smul] }

noncomputable def morseConsLinearCLM : (ℝ × MorseModel n) →L[ℝ] MorseModel (n + 1) :=
  morseConsLinear.toContinuousLinearMap

noncomputable def morseTailProj : MorseModel (n + 1) →L[ℝ] MorseModel n :=
  ({ toFun := fun v => morseTail v
     map_add' := by intro v w; exact morseTail_add v w
     map_smul' := by intro c v; exact morseTail_smul c v } :
      MorseModel (n + 1) →ₗ[ℝ] MorseModel n).toContinuousLinearMap

theorem hasFDerivAt_morseTailProj :
    HasFDerivAt (fun x : MorseModel (n + 1) => morseTail x) morseTailProj 0 := by
  simpa [morseTailProj] using (morseTailProj.hasFDerivAt)

theorem hasFDerivAt_morseCompletionMap
    (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (p' d' : MorseModel (n + 1) →L[ℝ] ℝ)
    (hs : HasFDerivAt (fun x => morsePivot a x) p' 0)
    (hd : HasFDerivAt (fun x => a x morseE0 (morseCons (0 : ℝ) (morseTail x))) d' 0)
    (hpiv : morsePivot a 0 ≠ 0) :
    HasFDerivAt (morseCompletionMap a) (morseCompletionDeriv a d').toContinuousLinearMap 0 := by
  have hsqrt := hasFDerivAt_sqrt_abs_morsePivot a p' hs hpiv
  have hcomplete := hasFDerivAt_morseComplete a p' d' hs hd hpiv
  have hprod : HasFDerivAt
      (fun x => Real.sqrt |morsePivot a x| * morseComplete a x)
      (Real.sqrt |morsePivot a 0| • (morseCompleteDeriv a d') +
        morseComplete a 0 • morseSqrtDeriv a p') 0 :=
    HasFDerivAt.mul hsqrt hcomplete
  have hprod' : HasFDerivAt
      (fun x => Real.sqrt |morsePivot a x| * morseComplete a x)
      (Real.sqrt |morsePivot a 0| • (morseCompleteDeriv a d')) 0 := by
    have hdeq : Real.sqrt |morsePivot a 0| • (morseCompleteDeriv a d') +
          morseComplete a 0 • morseSqrtDeriv a p' =
        Real.sqrt |morsePivot a 0| • (morseCompleteDeriv a d') := by
      ext v
      simp [morseComplete_zero]
    simpa [hdeq] using hprod
  have hpair : HasFDerivAt
      (fun x => (Real.sqrt |morsePivot a x| * morseComplete a x, morseTail x))
      ((Real.sqrt |morsePivot a 0| • (morseCompleteDeriv a d')).prod morseTailProj) 0 :=
    HasFDerivAt.prodMk hprod' hasFDerivAt_morseTailProj
  have hcons : HasFDerivAt (fun x : ℝ × MorseModel n => morseCons x.1 x.2)
      morseConsLinearCLM 0 := by
    simpa [morseConsLinearCLM, morseConsLinear] using (morseConsLinearCLM.hasFDerivAt)
  have hcomp : HasFDerivAt (fun x => morseConsLinearCLM (Real.sqrt |morsePivot a x| * morseComplete a x, morseTail x))
      (morseConsLinearCLM.comp
        ((Real.sqrt |morsePivot a 0| • (morseCompleteDeriv a d')).prod morseTailProj)) 0 :=
    by
      have hcons' : HasFDerivAt (fun p : ℝ × MorseModel n => morseConsLinearCLM p)
          morseConsLinearCLM (Real.sqrt |morsePivot a 0| * morseComplete a 0, morseTail 0) :=
        morseConsLinearCLM.hasFDerivAt
      exact HasFDerivAt.comp 0 (hg := hcons') (hf := hpair)
  have heq : (morseConsLinearCLM.comp
        ((Real.sqrt |morsePivot a 0| • (morseCompleteDeriv a d')).prod morseTailProj)) =
      (morseCompletionDeriv a d').toContinuousLinearMap := by
    ext v i
    dsimp [morseConsLinearCLM, morseConsLinear, morseTailProj, morseCompleteDeriv,
      morseCompletionDeriv, morseCompletionDerivMap, morseHeadProj, morseHead]
    cases i using Fin.cases with
    | zero =>
        simp only [morseCons, Fin.cons_zero, div_eq_mul_inv,
          add_apply, smul_apply]
        have hproj : (LinearMap.toContinuousLinearMap (LinearMap.proj (R := ℝ) 0)) v = v 0 := by
          simpa only [LinearMap.coe_toContinuousLinearMap'] using
            (LinearMap.proj_apply (R := ℝ) 0 v)
        rw [hproj]
        simp only [smul_eq_mul]
        ring
    | succ j =>
        simp only [morseCons, Fin.cons_succ]
  have hfinal : HasFDerivAt (fun x => morseConsLinearCLM (Real.sqrt |morsePivot a x| * morseComplete a x, morseTail x))
      (morseCompletionDeriv a d').toContinuousLinearMap 0 := by
    simpa [heq] using hcomp
  have hfun :
      (fun x => morseConsLinearCLM
        (Real.sqrt |morsePivot a x| * morseComplete a x, morseTail x)) =
        morseCompletionMap a := by
    funext x i
    rfl
  rw [← hfun]
  exact hfinal

noncomputable def morseCompletionDerivCLE
    (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (d' : MorseModel (n + 1) →L[ℝ] ℝ) (hpiv : morsePivot a 0 ≠ 0) (hd₀ : d' morseE0 = 0) :
    MorseModel (n + 1) ≃L[ℝ] MorseModel (n + 1) :=
  (LinearEquiv.ofBijective (morseCompletionDeriv a d')
    ⟨morseCompletionDeriv_injective a d' hpiv hd₀,
      morseCompletionDeriv_surjective a d' hpiv hd₀⟩).toContinuousLinearEquiv

theorem hasFDerivAt_morseCompletionMap_CLE
    (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (p' d' : MorseModel (n + 1) →L[ℝ] ℝ)
    (hs : HasFDerivAt (fun x => morsePivot a x) p' 0)
    (hd : HasFDerivAt (fun x => a x morseE0 (morseCons (0 : ℝ) (morseTail x))) d' 0)
    (hpiv : morsePivot a 0 ≠ 0) (hd₀ : d' morseE0 = 0) :
    HasFDerivAt (morseCompletionMap a)
      (morseCompletionDerivCLE a d' hpiv hd₀ : MorseModel (n + 1) →L[ℝ] MorseModel (n + 1)) 0 := by
  have heq :
      (morseCompletionDerivCLE a d' hpiv hd₀ : MorseModel (n + 1) →L[ℝ] MorseModel (n + 1)) =
        (morseCompletionDeriv a d').toContinuousLinearMap := by
    ext v
    rfl
  rw [heq]
  exact hasFDerivAt_morseCompletionMap a p' d' hs hd hpiv

theorem contDiffAt_morsePivotSqrt
    (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (hcontp : ContDiffAt ℝ 1 (fun x => morsePivot a x) 0) (hpiv : morsePivot a 0 ≠ 0) :
    ContDiffAt ℝ 1 (fun x => Real.sqrt |morsePivot a x|) 0 := by
  have habsp : ContDiffAt ℝ 1 (fun x => |morsePivot a x|) 0 := by
    exact ContDiffAt.comp 0 (contDiffAt_abs hpiv) hcontp
  have hsqrt : ContDiffAt ℝ 1 (Real.sqrt) |morsePivot a 0| :=
    Real.contDiffAt_sqrt (abs_pos.mpr hpiv).ne'
  simpa [Function.comp_def] using (ContDiffAt.comp 0 hsqrt habsp)

theorem contDiffAt_morseComplete
    (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (hcontp : ContDiffAt ℝ 1 (fun x => morsePivot a x) 0)
    (hcontd : ContDiffAt ℝ 1 (fun x => a x morseE0 (morseCons (0 : ℝ) (morseTail x))) 0)
    (hpiv : morsePivot a 0 ≠ 0) :
    ContDiffAt ℝ 1 (morseComplete a) 0 := by
  have hhead : ContDiffAt ℝ 1 (fun x : MorseModel (n + 1) => morseHead x) 0 := by
    simpa [morseHead, morseHeadProj] using
      ((morseHeadProj.contDiff.contDiffAt : ContDiffAt ℝ ⊤ (fun x => morseHeadProj x) 0).of_le
        (by decide : (1 : WithTop ℕ∞) ≤ ⊤))
  have hinv : ContDiffAt ℝ 1 (fun x => (morsePivot a x)⁻¹) 0 := hcontp.inv hpiv
  have hquot : ContDiffAt ℝ 1
      (fun x => a x morseE0 (morseCons (0 : ℝ) (morseTail x)) * (morsePivot a x)⁻¹) 0 :=
    ContDiffAt.mul hcontd hinv
  have hadd : ContDiffAt ℝ 1
      (fun x => morseHead x + a x morseE0 (morseCons (0 : ℝ) (morseTail x)) * (morsePivot a x)⁻¹) 0 :=
    ContDiffAt.add hhead hquot
  change ContDiffAt ℝ 1
    (fun x => morseHead x +
      a x morseE0 (morseCons (0 : ℝ) (morseTail x)) * (morsePivot a x)⁻¹) 0
  exact hadd

theorem contDiffAt_morseCompletionMap
    (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (hcontp : ContDiffAt ℝ 1 (fun x => morsePivot a x) 0)
    (hcontd : ContDiffAt ℝ 1 (fun x => a x morseE0 (morseCons (0 : ℝ) (morseTail x))) 0)
    (hpiv : morsePivot a 0 ≠ 0) :
    ContDiffAt ℝ 1 (morseCompletionMap a) 0 := by
  have hsqrt := contDiffAt_morsePivotSqrt a hcontp hpiv
  have hcomplete := contDiffAt_morseComplete a hcontp hcontd hpiv
  have hprod : ContDiffAt ℝ 1 (fun x => Real.sqrt |morsePivot a x| * morseComplete a x) 0 :=
    ContDiffAt.mul hsqrt hcomplete
  have htail : ContDiffAt ℝ 1 (fun x : MorseModel (n + 1) => morseTail x) 0 := by
    simpa [morseTail, morseTailProj] using
      ((morseTailProj.contDiff.contDiffAt : ContDiffAt ℝ ⊤ (fun x => morseTailProj x) 0).of_le
        (by decide : (1 : WithTop ℕ∞) ≤ ⊤))
  have hcons : ContDiffAt ℝ 1 (fun p : ℝ × MorseModel n => morseConsLinearCLM p)
      (Real.sqrt |morsePivot a 0| * morseComplete a 0, morseTail (0 : MorseModel (n + 1))) := by
    exact ((morseConsLinearCLM.contDiff.contDiffAt :
        ContDiffAt ℝ ⊤ (fun p => morseConsLinearCLM p)
          (Real.sqrt |morsePivot a 0| * morseComplete a 0, morseTail (0 : MorseModel (n + 1)))).of_le
      (by decide : (1 : WithTop ℕ∞) ≤ ⊤))
  have hpair : ContDiffAt ℝ 1
      (fun x => (Real.sqrt |morsePivot a x| * morseComplete a x, morseTail x)) 0 :=
    ContDiffAt.prodMk hprod htail
  have hcomp : ContDiffAt ℝ 1
      (fun x => morseConsLinearCLM (Real.sqrt |morsePivot a x| * morseComplete a x, morseTail x)) 0 :=
    ContDiffAt.comp 0 hcons hpair
  have hfun :
      (fun x => morseConsLinearCLM
        (Real.sqrt |morsePivot a x| * morseComplete a x, morseTail x)) =
        morseCompletionMap a := by
    funext x i
    rfl
  rw [← hfun]
  exact hcomp

theorem isLocalHomeomorphAt_morseCompletionMap
    (a : MorseModel (n + 1) → LinearMap.BilinForm ℝ (MorseModel (n + 1)))
    (p' d' : MorseModel (n + 1) →L[ℝ] ℝ)
    (hs : HasFDerivAt (fun x => morsePivot a x) p' 0)
    (hd : HasFDerivAt (fun x => a x morseE0 (morseCons (0 : ℝ) (morseTail x))) d' 0)
    (hpiv : morsePivot a 0 ≠ 0) (hd₀ : d' morseE0 = 0)
    (hcontp : ContDiffAt ℝ 1 (fun x => morsePivot a x) 0)
    (hcontd : ContDiffAt ℝ 1 (fun x => a x morseE0 (morseCons (0 : ℝ) (morseTail x))) 0) :
    ∃ φ : OpenPartialHomeomorph (MorseModel (n + 1)) (MorseModel (n + 1)),
      (φ : MorseModel (n + 1) → MorseModel (n + 1)) = morseCompletionMap a ∧ 0 ∈ φ.source := by
  let φ : OpenPartialHomeomorph (MorseModel (n + 1)) (MorseModel (n + 1)) :=
    ContDiffAt.toOpenPartialHomeomorph (f := morseCompletionMap a)
      (f' := morseCompletionDerivCLE a d' hpiv hd₀)
      (contDiffAt_morseCompletionMap a hcontp hcontd hpiv)
      (hasFDerivAt_morseCompletionMap_CLE a p' d' hs hd hpiv hd₀)
      (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  refine ⟨φ, ?_, ?_⟩
  · rw [ContDiffAt.toOpenPartialHomeomorph_coe]
  · exact ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _

noncomputable def morsePartial (f : MorseModel (n + 1) → ℝ) : MorseModel (n + 1) → ℝ :=
  fun x => fderiv ℝ f x morseE0

noncomputable def morsePartialMap (f : MorseModel (n + 1) → ℝ) : MorseModel (n + 1) → MorseModel (n + 1) :=
  fun x => morseCons (morsePartial f x) (morseTail x)

noncomputable def morsePartialDeriv (p' : MorseModel (n + 1) →L[ℝ] ℝ) :
    MorseModel (n + 1) →ₗ[ℝ] MorseModel (n + 1) :=
  { toFun := fun v => morseCons (p' v) (morseTail v)
    map_add' := by
      intro v w
      rw [morseTail_add, map_add, morseCons_add]
    map_smul' := by
      intro c v
      rw [morseTail_smul, map_smul, smul_eq_mul]
      rw [morseCons_smul]
      rfl }

theorem morsePartialDeriv_injective (p' : MorseModel (n + 1) →L[ℝ] ℝ)
    (h₀ : p' morseE0 ≠ 0) : Function.Injective (morsePartialDeriv p') := by
  intro v w h
  have hhead : p' v = p' w := by
    have := congrArg morseHead h
    simpa [morsePartialDeriv, morseHead, morseCons] using this
  have htail : morseTail v = morseTail w := by
    have := congrArg morseTail h
    change morseTail (morseCons (p' v) (morseTail v)) =
      morseTail (morseCons (p' w) (morseTail w)) at this
    rw [morseCons_tail, morseCons_tail] at this
    exact this
  have hlin : ∀ u : MorseModel (n + 1),
      p' u = morseHead u * p' morseE0 + p' (morseCons (0 : ℝ) (morseTail u)) := by
    intro u
    conv_lhs =>
      rw [morse_cons_decompose u, morseCons_eq_smul_add (morseHead u) (morseTail u)]
    simp [map_add, map_smul, smul_eq_mul]
  have hmul : morseHead v * p' morseE0 = morseHead w * p' morseE0 := by
    rw [hlin v, hlin w] at hhead
    rw [htail] at hhead
    linarith
  have : morseHead v = morseHead w := mul_right_cancel₀ h₀ hmul
  rw [morse_cons_decompose v, morse_cons_decompose w]
  rw [this, htail]

theorem morsePartialDeriv_surjective (p' : MorseModel (n + 1) →L[ℝ] ℝ)
    (h₀ : p' morseE0 ≠ 0) : Function.Surjective (morsePartialDeriv p') := by
  intro y
  let v : MorseModel (n + 1) :=
    morseCons ((morseHead y - p' (morseCons (0 : ℝ) (morseTail y))) / p' morseE0) (morseTail y)
  refine ⟨v, ?_⟩
  have hlin : p' v = morseHead v * p' morseE0 + p' (morseCons (0 : ℝ) (morseTail v)) := by
    conv_lhs =>
      rw [morse_cons_decompose v, morseCons_eq_smul_add (morseHead v) (morseTail v)]
    simp [map_add, map_smul, smul_eq_mul]
  have hmv : morseHead v = (morseHead y - p' (morseCons (0 : ℝ) (morseTail y))) / p' morseE0 := by
    simp [v, morseHead, morseCons]
  ext i
  cases i using Fin.cases with
  | zero =>
      have hzero : (morsePartialDeriv p' v) (0 : Fin (n + 1)) = p' v := by
        dsimp [morsePartialDeriv, morseCons]
        rfl
      rw [hzero]
      rw [hlin, hmv]
      have htv : morseTail v = morseTail y := by
        funext j
        simp [v, morseTail, morseCons, Fin.cons_succ]
      rw [htv]
      field_simp [h₀]
      simp [morseHead]
  | succ j =>
      simp [v, morseCons, morseTail, morsePartialDeriv, Fin.cons_succ]

noncomputable def morsePartialDerivCLE (p' : MorseModel (n + 1) →L[ℝ] ℝ)
    (h₀ : p' morseE0 ≠ 0) : MorseModel (n + 1) ≃L[ℝ] MorseModel (n + 1) :=
  (LinearEquiv.ofBijective (morsePartialDeriv p')
    (show Function.Bijective (morsePartialDeriv p') from
      ⟨morsePartialDeriv_injective p' h₀, morsePartialDeriv_surjective p' h₀⟩)).toContinuousLinearEquiv

theorem hasFDerivAt_morsePartialMap (f : MorseModel (n + 1) → ℝ)
    (hdf : DifferentiableAt ℝ (morsePartial f) 0)
    (h₀ : fderiv ℝ (morsePartial f) 0 morseE0 ≠ 0) :
    HasFDerivAt (morsePartialMap f)
      (morsePartialDerivCLE (fderiv ℝ (morsePartial f) 0) h₀ :
        MorseModel (n + 1) →L[ℝ] MorseModel (n + 1)) 0 := by
  have hcons : HasFDerivAt (fun p : ℝ × MorseModel n => morseConsLinearCLM p)
      morseConsLinearCLM (morsePartial f 0, morseTail (0 : MorseModel (n + 1))) :=
    morseConsLinearCLM.hasFDerivAt
  have hhead : HasFDerivAt (fun x : MorseModel (n + 1) => morsePartial f x)
      (fderiv ℝ (morsePartial f) 0) 0 := hdf.hasFDerivAt
  have htail : HasFDerivAt (fun x : MorseModel (n + 1) => morseTail x) morseTailProj 0 :=
    hasFDerivAt_morseTailProj
  have hpair : HasFDerivAt (fun x => (morsePartial f x, morseTail x))
      ((fderiv ℝ (morsePartial f) 0).prod morseTailProj) 0 :=
    HasFDerivAt.prodMk hhead htail
  have hcomp : HasFDerivAt (fun x => morseConsLinearCLM (morsePartial f x, morseTail x))
      (morseConsLinearCLM.comp ((fderiv ℝ (morsePartial f) 0).prod morseTailProj)) 0 :=
    HasFDerivAt.comp 0 (hg := hcons) (hf := hpair)
  have heq : (morseConsLinearCLM.comp ((fderiv ℝ (morsePartial f) 0).prod morseTailProj)) =
      (morsePartialDerivCLE (fderiv ℝ (morsePartial f) 0) h₀ :
        MorseModel (n + 1) →L[ℝ] MorseModel (n + 1)) := by
    ext v
    simp [morseConsLinearCLM, morseConsLinear, morseTailProj, morsePartialDerivCLE,
      morsePartialDeriv]
  rw [heq] at hcomp
  have hfun :
      (fun x => morseConsLinearCLM (morsePartial f x, morseTail x)) = morsePartialMap f := by
    funext x i
    rfl
  rw [← hfun]
  exact hcomp

theorem isLocalHomeomorphAt_morsePartialMap (f : MorseModel (n + 1) → ℝ)
    (hdf : DifferentiableAt ℝ (morsePartial f) 0)
    (hcont : ContDiffAt ℝ 1 (morsePartial f) 0)
    (h₀ : fderiv ℝ (morsePartial f) 0 morseE0 ≠ 0) :
    ∃ φ : OpenPartialHomeomorph (MorseModel (n + 1)) (MorseModel (n + 1)),
      (φ : MorseModel (n + 1) → MorseModel (n + 1)) = morsePartialMap f ∧ 0 ∈ φ.source := by
  have hcont : ContDiffAt ℝ 1 (morsePartialMap f) 0 := by
    have hhead : ContDiffAt ℝ 1 (morsePartial f) 0 := hcont
    have htail : ContDiffAt ℝ 1 (fun x : MorseModel (n + 1) => morseTail x) 0 := by
      simpa [morseTail, morseTailProj] using
        ((morseTailProj.contDiff.contDiffAt : ContDiffAt ℝ ⊤ (fun x => morseTailProj x) 0).of_le
          (by decide : (1 : WithTop ℕ∞) ≤ ⊤))
    have hpair : ContDiffAt ℝ 1 (fun x => (morsePartial f x, morseTail x)) 0 :=
      ContDiffAt.prodMk hhead htail
    have hcons : ContDiffAt ℝ 1 (fun p : ℝ × MorseModel n => morseConsLinearCLM p)
        (morsePartial f 0, morseTail (0 : MorseModel (n + 1))) := by
      exact ((morseConsLinearCLM.contDiff.contDiffAt : ContDiffAt ℝ ⊤ (fun p => morseConsLinearCLM p)
        (morsePartial f 0, morseTail (0 : MorseModel (n + 1)))).of_le
        (by decide : (1 : WithTop ℕ∞) ≤ ⊤))
    have hcomp : ContDiffAt ℝ 1
        (fun x => morseConsLinearCLM (morsePartial f x, morseTail x)) 0 :=
      ContDiffAt.comp 0 hcons hpair
    have hfun :
        (fun x => morseConsLinearCLM (morsePartial f x, morseTail x)) = morsePartialMap f := by
      funext x i
      rfl
    rw [← hfun]
    exact hcomp
  let φ : OpenPartialHomeomorph (MorseModel (n + 1)) (MorseModel (n + 1)) :=
    ContDiffAt.toOpenPartialHomeomorph (f := morsePartialMap f)
      (f' := morsePartialDerivCLE (fderiv ℝ (morsePartial f) 0) h₀)
      hcont (hasFDerivAt_morsePartialMap f hdf h₀) (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  refine ⟨φ, ?_, ?_⟩
  · rw [ContDiffAt.toOpenPartialHomeomorph_coe]
  · exact ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _

noncomputable def morseCriticalSection (φ : OpenPartialHomeomorph (MorseModel (n + 1)) (MorseModel (n + 1)))
    (x' : MorseModel n) : ℝ :=
  morseHead (φ.symm (morseCons (0 : ℝ) x'))

theorem morseCriticalSection_eq (f : MorseModel (n + 1) → ℝ)
    (φ : OpenPartialHomeomorph (MorseModel (n + 1)) (MorseModel (n + 1)))
    (hφ : (φ : MorseModel (n + 1) → MorseModel (n + 1)) = morsePartialMap f)
    {x' : MorseModel n} (hy : morseCons (0 : ℝ) x' ∈ φ.target) :
    morsePartial f (morseCons (morseCriticalSection φ x') x') = 0 := by
  have hrinv : φ (φ.symm (morseCons (0 : ℝ) x')) = morseCons (0 : ℝ) x' := φ.right_inv hy
  have hmorse : morsePartialMap f (φ.symm (morseCons (0 : ℝ) x')) = morseCons (0 : ℝ) x' := by
    simpa [hφ] using hrinv
  have hhead : morsePartial f (φ.symm (morseCons (0 : ℝ) x')) = 0 := by
    have := congrArg morseHead hmorse
    simpa [morsePartialMap, morseHead, morseCons] using this
  have htail : morseTail (φ.symm (morseCons (0 : ℝ) x')) = x' := by
    have := congrArg morseTail hmorse
    funext j
    simpa [morsePartialMap, morseTail, morseCons] using congrFun this j
  have hdecomp : φ.symm (morseCons (0 : ℝ) x') =
      morseCons (morseHead (φ.symm (morseCons (0 : ℝ) x'))) x' := by
    rw [morse_cons_decompose (φ.symm (morseCons (0 : ℝ) x'))]
    exact congrArg (morseCons (morseHead (φ.symm (morseCons (0 : ℝ) x')))) htail
  rw [morseCriticalSection]
  rw [← hdecomp]
  exact hhead

theorem morseCriticalSection_tail (f : MorseModel (n + 1) → ℝ)
    (φ : OpenPartialHomeomorph (MorseModel (n + 1)) (MorseModel (n + 1)))
    (hφ : (φ : MorseModel (n + 1) → MorseModel (n + 1)) = morsePartialMap f)
    {x' : MorseModel n} (hy : morseCons (0 : ℝ) x' ∈ φ.target) :
    morseTail (φ.symm (morseCons (0 : ℝ) x')) = x' := by
  have hφf : φ (φ.symm (morseCons (0 : ℝ) x')) = morsePartialMap f (φ.symm (morseCons (0 : ℝ) x')) := by
    rw [hφ]
  rw [φ.right_inv hy] at hφf
  have := congrArg morseTail hφf
  funext j
  simpa [morsePartialMap, morseTail, morseCons] using (congrFun this j).symm

theorem morseCriticalSection_zero (f : MorseModel (n + 1) → ℝ)
    (φ : OpenPartialHomeomorph (MorseModel (n + 1)) (MorseModel (n + 1)))
    (hφ : (φ : MorseModel (n + 1) → MorseModel (n + 1)) = morsePartialMap f)
    (hcrit : fderiv ℝ f 0 = 0) (hsrc : (0 : MorseModel (n + 1)) ∈ φ.source) :
    φ.symm (morseCons (0 : ℝ) (0 : MorseModel n)) = 0 := by
  have hφ0 : φ 0 = 0 := by
    have hφm : φ 0 = morsePartialMap f 0 := by rw [hφ]
    rw [hφm]
    funext i
    cases i using Fin.cases <;> simp [morsePartialMap, morsePartial, hcrit, morseCons, morseTail]
  have hz : morseCons (0 : ℝ) (0 : MorseModel n) = (0 : MorseModel (n + 1)) := by
    funext i
    cases i using Fin.cases <;> simp [morseCons]
  rw [hz]
  conv_lhs => rw [← hφ0]
  exact φ.left_inv hsrc

end Completion

end DifferentialGeometry.Topology.Morse

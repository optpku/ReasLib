/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Calculus.SeriesDerivatives
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-!
# Differentiating a scalar power series on a normed algebra

A continuous linear input and a continuous linear functional on the output
are allowed. Convergence is measured at the image of the input, in the
algebra norm.
-/

public section

noncomputable section

open Metric
open scoped ENNReal

namespace FormalMultilinearSeries

/-- The scalar second derivative in the original indexing, including the first
two vanishing terms. -/
theorem hasSum_ofScalars_second {a : ℕ → ℝ} {x : ℝ}
    (hx : (‖x‖₊ : ℝ≥0∞) < (ofScalars ℝ a).radius) :
    HasSum (fun m => a m * ((m*(m-1) : ℕ) : ℝ) * x^(m-2))
      (iteratedDeriv 2 (ofScalarsSum a) x) := by
  have h := (ofScalars ℝ a).hasSum_iteratedFDeriv_diag hx (fun _ : Fin 2 => (1:ℝ))
  refine h.congr_fun ?_
  intro m
  simp only [← iteratedDeriv_eq_iteratedFDeriv, ofScalars_apply_eq, smul_eq_mul,
    iteratedDeriv_const_mul_field, iteratedDeriv_pow, Nat.descFactorial_succ,
    Nat.descFactorial_zero, Nat.sub_zero, mul_one, Nat.cast_mul]
  ring

variable {A E : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [NormOneClass A] [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [CompleteSpace A] in
theorem ofScalars_radius_eq_real (a : ℕ → ℝ) :
    (ofScalars A a).radius = (ofScalars ℝ a).radius :=
  le_antisymm (radius_le_of_le (by intro n; simp only [ofScalars_norm, le_refl]))
    (radius_le_of_le (by intro n; simp only [ofScalars_norm, le_refl]))

/-- Differentiate the sum of `a m * T ((L y)^m)` along any tuple of directions. -/
theorem hasSum_ofScalars_linear (L : E →L[ℝ] A) (T : A →L[ℝ] ℝ)
    {a : ℕ → ℝ} {x : E} (hx : (‖L x‖₊ : ℝ≥0∞) < (ofScalars ℝ a).radius)
    {k : ℕ} (v : Fin k → E) :
    HasSum (fun m => a m * iteratedFDeriv ℝ k (fun y => T ((L y)^m)) x v)
      (iteratedFDeriv ℝ k (fun y => T ((ofScalars A a).sum (L y))) x v) := by
  let p := ofScalars A a
  have h : (‖L x‖₊ : ℝ≥0∞) < p.radius := by simpa [p, ofScalars_radius_eq_real] using hx
  let U := eball (0:A) p.radius
  have ho : IsOpen U := isOpen_eball
  have hm : L x ∈ U := by simpa [U, mem_eball, edist_zero_right] using! h
  have hn : ContDiffOn ℝ k p.sum U := by
    intro z hz
    exact ((p.hasFPowerSeriesOnBall (lt_of_le_of_lt bot_le h)).analyticAt_of_mem hz).contDiffAt.contDiffWithinAt
  have hd {f : A → A} (hf : ContDiffOn ℝ k f U) :
      iteratedFDeriv ℝ k (fun y => T (f (L y))) x v =
        T (iteratedFDeriv ℝ k f (L x) (fun i => L (v i))) := by
    have e := L.iteratedFDerivWithin_comp_right hf ho.uniqueDiffOn
      (ho.preimage L.continuous).uniqueDiffOn hm (i := k) le_rfl
    rw [iteratedFDerivWithin_of_isOpen k (ho.preimage L.continuous) hm,
      iteratedFDerivWithin_of_isOpen k ho hm] at e
    have hg : ContDiffAt ℝ k (f ∘ L) x :=
      (hf.contDiffAt (ho.mem_nhds hm)).comp x L.contDiff.contDiffAt
    rw [show (fun y => T (f (L y))) = T ∘ (f ∘ L) from rfl,
      T.iteratedFDeriv_comp_left hg le_rfl, e]
    rfl
  rw [hd hn]
  refine (T.hasSum (p.hasSum_iteratedFDeriv_diag h (fun i => L (v i)))).congr_fun ?_
  intro m
  have hpow : ContDiff ℝ k (fun z : A => z^m) := by fun_prop
  rw [hd hpow.contDiffOn]
  simp only [p, ofScalars_apply_eq, iteratedFDeriv_const_smul_apply' (hpow.contDiffAt (x := L x)),
    _root_.smul_apply, map_smul, smul_eq_mul]

end FormalMultilinearSeries

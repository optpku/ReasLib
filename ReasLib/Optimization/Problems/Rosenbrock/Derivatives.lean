/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Problems.Rosenbrock
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Rosenbrock gradient and Hessian in two coordinates
-/

@[expose] public section

noncomputable section

namespace Rosenbrock

open Filter Topology

local notation "P" => rosenbrockPoint


def residual (x : P) := x 0^2 - x 1

def grad₀ (x : P) := 2*(x 0-1) + 400*x 0*residual x

def grad₁ (x : P) := -200*residual x

def vector (x : P) : P := !₂[grad₀ x,grad₁ x]

theorem value (x : P) :
    rosenbrockFunction x = 100*residual x^2 + (1-x 0)^2 := by
  unfold rosenbrockFunction residual
  ring

theorem grad_at (x : P) : HasGradientAt rosenbrockFunction (vector x) x := by
  have a := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 0
  have b := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 1
  have h := ((((b.sub (a.pow 2)).pow 2).const_mul 100).add ((a.const_sub 1).pow 2))
  rw [hasGradientAt_iff_hasFDerivAt]
  convert! h using 1
  ext v
  norm_num [vector,grad₀,grad₁,residual,EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct,Fin.sum_univ_two]
  ring

theorem gradient_eq (x : P) : gradient rosenbrockFunction x = vector x := (grad_at x).gradient

theorem coords (x : P) :
    x = x 0 • (!₂[1,0] : P) + x 1 • (!₂[0,1] : P) := by
  ext i
  fin_cases i <;> simp

theorem hess_apply (x d : P) : fderiv ℝ (gradient rosenbrockFunction) x d =
    !₂[(2+400*residual x+800*x 0^2)*d 0 - 400*x 0*d 1,
       -400*x 0*d 0 + 200*d 1] := by
  have a := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 0
  have b := PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 1
  have hr := (a.pow 2).sub b
  have h₀ := ((a.sub_const 1).const_mul 2).add ((a.const_mul 400).mul hr)
  have h₁ := hr.const_mul (-200)
  have h := (h₀.smul_const (!₂[1,0] : P)).add (h₁.smul_const (!₂[0,1] : P))
  rw [show gradient rosenbrockFunction =
      (fun y : P => grad₀ y • (!₂[1,0] : P)) + (fun y => grad₁ y • (!₂[0,1] : P)) from
    funext fun y => (gradient_eq y).trans (coords (vector y))]
  erw [h.fderiv]
  ext i
  fin_cases i <;> norm_num [residual] <;> ring

theorem tendsto_of_value {v : ℕ → P}
    (h : Tendsto (fun k => rosenbrockFunction (v k)) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 rosenbrockMinimizer) := by
  have ht := h.sqrt
  rw [Real.sqrt_zero] at ht
  have he : Tendsto (fun k => 1-v k 0) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) ht
    apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs,sq_abs,value]
    linarith only [sq_nonneg (residual (v k))]
  have hr : Tendsto (fun k => residual (v k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) ht
    apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs,sq_abs,value]
    linarith only [sq_nonneg (residual (v k)),sq_nonneg (1-v k 0)]
  have h₀ : Tendsto (fun k => v k 0) atTop (𝓝 1) := by simpa using he.const_sub 1
  have h₁ : Tendsto (fun k => v k 1) atTop (𝓝 1) := by
    simpa [residual] using (h₀.pow 2).sub hr
  have hc := (h₀.smul_const (!₂[1,0] : P)).add (h₁.smul_const (!₂[0,1] : P))
  rw [coords rosenbrockMinimizer]
  exact hc.congr (fun k => (coords (v k)).symm)

end Rosenbrock

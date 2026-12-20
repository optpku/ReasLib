/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import LeanCert.Analysis.HadamardSupport.Analysis.SpecialFunctions.Log.ExpGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import ReasLib.Analysis.SpecialFunctions.Pow.Weighted

/-!
# Growth of entire functions

The order bound is stable under sums, products and translations.
A logarithmic bound of size O(r log r) gives order at most one and can
also be used directly with the zero-counting estimate.
-/

@[expose] public section

namespace Complex.Hadamard

/-- An entire function has order at most `ρ` if it satisfies the `ε`-family growth bound used in
this formalization.

For every `ε > 0`, the norm is bounded by an exponential of order `ρ + ε`. This formulation is
the convenient finite-order input for the Jensen/counting estimates used in the Hadamard
factorization pipeline. -/
def EntireOfOrderAtMost (ρ : ℝ) (f : ℂ → ℂ) : Prop :=
    Differentiable ℂ f ∧ ∀ ε : ℝ, 0 < ε →
  ∃ C > 0, ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (ρ + ε))

namespace EntireOfOrderAtMost

theorem differentiable {ρ : ℝ} {f : ℂ → ℂ} (h : EntireOfOrderAtMost ρ f) :
    Differentiable ℂ f :=
  h.1

theorem exists_bound {ρ ε : ℝ} {f : ℂ → ℂ} (h : EntireOfOrderAtMost ρ f)
    (hε : 0 < ε) :
    ∃ C > 0, ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (ρ + ε)) :=
  h.2 ε hε

/-- A single exponential bound of order `ρ` implies the `ε`-family bound defining
`EntireOfOrderAtMost`. -/
theorem of_norm_le_exp {ρ : ℝ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hbound : ∃ C > 0, ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)) :
    EntireOfOrderAtMost ρ f := by
  refine ⟨hf, ?_⟩
  rintro ε hε
  rcases hbound with ⟨C, hC, hCbound⟩
  refine ⟨C, hC, ?_⟩
  exact Real.norm_le_exp_mul_rpow_of_exponent_le (f := f)
    (r := fun z : ℂ => 1 + ‖z‖) hC.le
    (fun z => by linarith [norm_nonneg z]) (by linarith : ρ ≤ ρ + ε) hCbound

/-- A finite-order bound gives a logarithmic growth bound at any larger exponent. -/
theorem exists_log_growth {ρ τ : ℝ} {f : ℂ → ℂ} (h : EntireOfOrderAtMost ρ f)
    (hτ : ρ < τ) (hτ_nonneg : 0 ≤ τ) :
    ∃ C' > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C' * (1 + ‖z‖) ^ τ := by
  rcases h.exists_bound (sub_pos.2 hτ) with ⟨C, hCpos, hC⟩
  have hnorm : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ) := by
    intro z
    simpa [sub_add_cancel] using (hC z)
  exact Real.log_growth_of_norm_le_exp_mul_rpow (f := f)
    (r := fun z : ℂ => 1 + ‖z‖) hCpos hτ_nonneg
    (fun z => by linarith [norm_nonneg z]) hnorm

/-- Finite order is invariant under translation of the input. -/
theorem comp_add_const {ρ : ℝ} {f : ℂ → ℂ} (h : EntireOfOrderAtMost ρ f)
    (hρ : 0 ≤ ρ) (c : ℂ) :
    EntireOfOrderAtMost ρ (fun z : ℂ => f (z + c)) := by
  refine ⟨h.differentiable.comp (differentiable_id.add (differentiable_const c)), ?_⟩
  intro ε hε
  rcases h.exists_bound hε with ⟨C, hC, hCbound⟩
  let A : ℝ := 1 + ‖c‖
  let C' : ℝ := C * A ^ (ρ + ε)
  have hApos : 0 < A := by
    dsimp [A]
    positivity
  have hτnonneg : 0 ≤ ρ + ε := by linarith
  refine ⟨C', mul_pos hC (Real.rpow_pos_of_pos hApos _), ?_⟩
  intro z
  have hbase :
      1 + ‖z + c‖ ≤ A * (1 + ‖z‖) := by
    dsimp [A]
    have hnorm : ‖z + c‖ ≤ ‖z‖ + ‖c‖ := norm_add_le z c
    nlinarith [norm_nonneg z, norm_nonneg c]
  have hpow :
      (1 + ‖z + c‖) ^ (ρ + ε) ≤ (A * (1 + ‖z‖)) ^ (ρ + ε) := by
    exact Real.rpow_le_rpow (by positivity) hbase hτnonneg
  calc
    ‖f (z + c)‖ ≤ Real.exp (C * (1 + ‖z + c‖) ^ (ρ + ε)) := hCbound (z + c)
    _ ≤ Real.exp (C' * (1 + ‖z‖) ^ (ρ + ε)) := by
      refine Real.exp_le_exp.2 ?_
      calc
        C * (1 + ‖z + c‖) ^ (ρ + ε) ≤ C * (A * (1 + ‖z‖)) ^ (ρ + ε) := by
          exact mul_le_mul_of_nonneg_left hpow hC.le
        _ = C' * (1 + ‖z‖) ^ (ρ + ε) := by
          rw [Real.mul_rpow (le_of_lt hApos) (by positivity : 0 ≤ 1 + ‖z‖)]
          ring

/-- Finite order is invariant under subtracting a constant from the input. -/
theorem comp_sub_const {ρ : ℝ} {f : ℂ → ℂ} (h : EntireOfOrderAtMost ρ f)
    (hρ : 0 ≤ ρ) (c : ℂ) :
    EntireOfOrderAtMost ρ (fun z : ℂ => f (z - c)) := by
  simpa [sub_eq_add_neg] using h.comp_add_const hρ (-c)

variable {ρ : ℝ} {f g : ℂ → ℂ}

theorem mul (hf : EntireOfOrderAtMost ρ f) (hg : EntireOfOrderAtMost ρ g) :
    EntireOfOrderAtMost ρ (fun z ↦ f z * g z) := by
  refine ⟨hf.differentiable.mul hg.differentiable, fun ε hε ↦ ?_⟩
  obtain ⟨C, hC, h₁⟩ := hf.exists_bound hε
  obtain ⟨D, hD, h₂⟩ := hg.exists_bound hε
  refine ⟨C + D, by positivity, fun z ↦ ?_⟩
  rw [norm_mul, add_mul, Real.exp_add]
  exact mul_le_mul (h₁ z) (h₂ z) (norm_nonneg _) (Real.exp_pos _).le

theorem add (hf : EntireOfOrderAtMost ρ f) (hg : EntireOfOrderAtMost ρ g) (hρ : 0 ≤ ρ) :
    EntireOfOrderAtMost ρ (fun z ↦ f z + g z) := by
  refine ⟨hf.differentiable.add hg.differentiable, fun ε hε ↦ ?_⟩
  obtain ⟨C, hC, h₁⟩ := hf.exists_log_growth (lt_add_of_pos_right ρ hε) (by linarith)
  obtain ⟨D, hD, h₂⟩ := hg.exists_log_growth (lt_add_of_pos_right ρ hε) (by linarith)
  refine ⟨C + D, by positivity, fun z ↦ ?_⟩
  apply Real.le_exp_of_log_one_add_le (norm_nonneg _)
  rw [add_mul]
  refine le_trans ?_ (add_le_add (h₁ z) (h₂ z))
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) (by
    nlinarith [norm_add_le (f z) (g z), mul_nonneg (norm_nonneg (f z)) (norm_nonneg (g z))])

theorem const (hρ : 0 ≤ ρ) (c : ℂ) : EntireOfOrderAtMost ρ (fun _ ↦ c) := by
  apply of_norm_le_exp (differentiable_const _)
  refine ⟨1 + ‖c‖, by positivity, fun z ↦ ?_⟩
  exact le_trans ((le_add_of_nonneg_left zero_le_one).trans
    (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow (le_add_of_nonneg_right (norm_nonneg z)) hρ))) (Real.le_exp_self _)

theorem id (hρ : 0 ≤ ρ) : EntireOfOrderAtMost ρ (fun z ↦ z) := by
  refine ⟨differentiable_id, fun ε hε ↦ ?_⟩
  have ht := add_pos_of_nonneg_of_pos hρ hε
  refine ⟨1 / (ρ + ε), by positivity, fun z ↦ Real.le_exp_of_log_one_add_le (norm_nonneg _) ?_⟩
  rw [one_div, inv_mul_eq_div]
  exact Real.log_le_rpow_div (by positivity) ht

theorem of_log_mul_log (hf : Differentiable ℂ f)
    (h : ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) * Real.log (2 + ‖z‖)) :
    EntireOfOrderAtMost 1 f := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨hf, fun ε hε ↦ ⟨C * 2 ^ ε / ε, by positivity, fun z ↦ ?_⟩⟩
  apply Real.le_exp_of_log_one_add_le (norm_nonneg _)
  refine (h z).trans ?_
  have hx : 0 < 1 + ‖z‖ := by positivity
  have hle := Real.mul_log_le_rpow_of_le_mul hx (by positivity : 0 < 2 + ‖z‖)
    two_pos (by linarith [norm_nonneg z]) hε
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hle hC.le).trans_eq ?_
  ring

end EntireOfOrderAtMost
end Complex.Hadamard

/-- Extend an exponential estimate outside a ball to a global logarithmic
bound. Any positive lower bound on the radial weight is sufficient. -/
theorem Continuous.exists_log_norm_le_mul_of_le_exp {E F : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [NormedAddCommGroup F] {f : E → F} (hf : Continuous f)
    {g : ℝ → ℝ} {d R C : ℝ} (hd : 0 < d) (hg : ∀ r ≥ 0, d ≤ g r)
    (hC : 0 ≤ C) (h : ∀ x : E, R ≤ ‖x‖ → ‖f x‖ ≤ Real.exp (C * g ‖x‖)) :
    ∃ K > 0, ∀ x : E, Real.log (1 + ‖f x‖) ≤ K * g ‖x‖ := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨C + (1 + |M|) / d, by positivity, fun x ↦ ?_⟩
  have hgd := hg ‖x‖ (norm_nonneg _)
  have hp := mul_nonneg hC (hd.le.trans hgd)
  have hle : 1 + |M| ≤ (1 + |M|) / d * g ‖x‖ :=
    (div_mul_cancel₀ _ hd.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left hgd (by positivity))
  rw [add_mul]
  rcases le_total ‖x‖ R with hx | hx
  · have hb := hM x (by simpa using hx)
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ‖f x‖), le_abs_self M]
  have he := Real.one_le_exp hp
  have hb : 1 + ‖f x‖ ≤ 2 * Real.exp (C * g ‖x‖) := by linarith [h x hx]
  refine (Real.log_le_log (by positivity) hb).trans ?_
  rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
  linarith [Real.log_le_sub_one_of_pos zero_lt_two, abs_nonneg M]

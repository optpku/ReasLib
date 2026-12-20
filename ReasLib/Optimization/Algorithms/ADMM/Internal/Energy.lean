/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.Sequences
public import ReasLib.Analysis.Calculus.LeastSquares
public import ReasLib.Analysis.Convex.Subdifferential.Within.Basic
public import ReasLib.Analysis.Convex.Subdifferential.Within.ClosedGraph
public import ReasLib.Analysis.Convex.Subdifferential.Within.InnerProduct
public import ReasLib.Analysis.Convex.Subdifferential.Within.Real
public import ReasLib.Analysis.Normed.Convex
public import ReasLib.Analysis.Series.SummationByParts
public import ReasLib.Lean.PrivateAccess
public import ReasLib.Optimization.Algorithms.ADMM.EnergyConvergence
public import ReasLib.Optimization.Algorithms.ADMM.PotentialDescent
public import ReasLib.Optimization.Algorithms.ADMM.Scheme
import all ReasLib.Optimization.Algorithms.ADMM.Internal.Context
import all ReasLib.Optimization.Algorithms.ADMM.Internal.Estimates

/-!
# Energy descent for a two-block ADMM orbit

For a convex ADMM orbit and a fixed KKT point, the descent inequalities bound
the squared feasibility residual and the squared change in the second block's
image by a drop in the potential. The estimates treat multiplier steps up to
one and steps above one within the golden-ratio range. The potential controls
the multiplier and second-image errors, and its successive drops are summable.
-/

noncomputable section

namespace ADMM
open Set InnerProductSpace Topology Filter InnerProduct Bornology Metric Real
open scoped Pointwise NNReal
section Hilbert
variable {E₁ E₂ F : Type*}
variable [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable (admm : ConvexOrbit E₁ E₂ F)
variable (admm_kkt : KKTPoint admm)
namespace Proof
variable {admm admm_kkt}
local notation "f₁" => admm.f₁
local notation "f₂" => admm.f₂
local notation "A₁" => admm.A₁
local notation "A₂" => admm.A₂
local notation "b" => admm.b
local notation "x₁" => admm.x₁
local notation "x₂" => admm.x₂
local notation "y" => admm.y
local notation "τ" => admm.τ
local notation "ρ" => admm.ρ
local notation "x₁'" => admm_kkt.x₁
local notation "x₂'" => admm_kkt.x₂
local notation "y'" => admm_kkt.y
local notation "A₁†" => ContinuousLinearMap.adjoint A₁
local notation "A₂†" => ContinuousLinearMap.adjoint A₂
local notation "⟪" a₁ ", " a₂ "⟫" => @inner ℝ _ _ a₁ a₂
local notation "e₁" => ADMM.Proof.e₁ (admm := admm) (admm_kkt := admm_kkt)
local notation "e₂" => ADMM.Proof.e₂ (admm := admm) (admm_kkt := admm_kkt)
local notation "ey" => ADMM.Proof.ey (admm := admm) (admm_kkt := admm_kkt)
local notation "u" => ADMM.Proof.u (admm := admm) (admm_kkt := admm_kkt)
local notation "v" => ADMM.Proof.v (admm := admm) (admm_kkt := admm_kkt)
local notation "Ψ" => ADMM.Proof.Ψ (admm := admm) (admm_kkt := admm_kkt)
local notation "Φ" => ADMM.Proof.Φ (admm := admm) (admm_kkt := admm_kkt)
local notation "υ" => ADMM.Proof.υ (admm := admm)
local notation "M" => ADMM.Proof.M (admm := admm)

private lemma inner_eq_norm {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
      (a₁ a₂ : X) : inner ℝ a₁ a₂ = 1/2 * (‖a₁‖^2 + ‖a₂‖^2 - ‖a₁- a₂‖^2) := by
   rw [norm_sub_sq (𝕜 := ℝ) a₁ a₂];ring_nf;
   rfl

include admm admm_kkt in private lemma Φ_isdescending_eq2' :
      ∀ n , (τ * ρ) • (A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b) = ey (n+1) - ey n:=by
   intro n
   rw [(Φ_isdescending_eq1 (admm := admm)), (Φ_isdescending_eq2 (admm := admm) (admm_kkt := admm_kkt))]
   simp only [one_div, mul_inv_rev]
   rw [smul_smul, mul_assoc]
   nth_rw 2 [← mul_assoc]
   rw [mul_inv_cancel₀, one_mul, mul_inv_cancel₀, one_smul]
   rcases admm.htau with ⟨h₁, _⟩
   apply ne_of_gt h₁
   apply ne_of_gt admm.hrho

include admm admm_kkt in private lemma energy_hypotheses  (n : ℕ+) :
    ey (n+1) - ey n = (τ * ρ) • (A₁ (e₁ (n+1)) + A₂ (e₂ (n+1))) ∧
    (0 ≤ inner ℝ (-ey (n+1) - ((1-τ)*ρ) • (A₁ (e₁ (n+1)) + A₂ (e₂ (n+1))) +
        ρ • (A₂ (e₂ (n+1)) - A₂ (e₂ n)))
        ((A₁ (e₁ (n+1)) + A₂ (e₂ (n+1))) - A₂ (e₂ (n+1))) +
      inner ℝ (-ey (n+1) - ((1-τ)*ρ) • (A₁ (e₁ (n+1)) + A₂ (e₂ (n+1)))) (A₂ (e₂ (n+1)))) ∧
    inner ℝ (ρ • (A₁ (e₁ (n+1)) + A₂ (e₂ (n+1))) -
      ((1-τ)*ρ) • (A₁ (e₁ n) + A₂ (e₂ n))) (A₂ (e₂ (n+1)) - A₂ (e₂ n)) ≤ 0 := by
  have hD : A₂ (e₂ (n+1)) - A₂ (e₂ n) = A₂ (x₂ (n+1) - x₂ n) := by
    simp only [ADMM.Proof.e₂, map_sub]
    module
  constructor
  · rw [← (Φ_isdescending_eq3 (admm := admm) (admm_kkt := admm_kkt)) (n : ℕ)]
    exact ((Φ_isdescending_eq2' (admm := admm) (admm_kkt := admm_kkt)) (n : ℕ)).symm
  constructor
  · have hu := (expended_u_gt_zero (admm := admm) (admm_kkt := admm_kkt)) (n : ℕ)
    have hv := (expended_v_gt_zero (admm := admm) (admm_kkt := admm_kkt)) (n : ℕ)
    have hback : A₂ (x₂ n - x₂ (n+1)) = -(A₂ (e₂ (n+1)) - A₂ (e₂ n)) := by
      rw [hD]; simp only [map_sub]; module
    rw [hback, smul_neg, sub_neg_eq_add] at hu
    simpa only [add_sub_cancel_right] using add_nonneg hu hv
  · have h := (Φ_isdescending_inequ3 (admm := admm) (admm_kkt := admm_kkt)) n
    have hM : M (n+1) = ((1-τ)*ρ) * inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₁ (e₁ n) + A₂ (e₂ n)) := by
      change ((1-τ)*ρ) * inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₁ (x₁ n) + A₂ (x₂ n) - b) = _
      rw [(Φ_isdescending_eq3' (admm := admm) (admm_kkt := admm_kkt)) n]
    rw [hM, (Φ_isdescending_eq3 (admm := admm) (admm_kkt := admm_kkt)) (n : ℕ), ← hD] at h
    simp only [inner_sub_left, real_inner_smul_left]
    rw [real_inner_comm (A₂ (e₂ (n+1)) - A₂ (e₂ n)) (A₁ (e₁ (n+1)) + A₂ (e₂ (n+1))),
      real_inner_comm (A₂ (e₂ (n+1)) - A₂ (e₂ n)) (A₁ (e₁ n) + A₂ (e₂ n))]
    linarith

include admm admm_kkt in private lemma Φ_isdescending_inequ5' : ∀ n : ℕ+,
      1 / (τ * ρ) * (‖ey n‖^2 - ‖ey (n+1)‖^2) - (2 - τ) * ρ * ‖A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b‖^2
      + 2 * (M (n+1)) - ρ * ‖A₂ (x₂ (n+1) - x₂ n)‖^2 - ρ * ‖A₂ (e₂ (n+1))‖^2 + ρ * ‖A₂ (e₂ n)‖ ^ 2
      = 2 * (1 / (τ * ρ) * (inner ℝ (ey (n+1)) ((ey n)-(ey (n+1)))) -
      (1 - τ) * ρ * ‖A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b‖^2
      + M (n+1) - ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₂ (e₂ (n+1))))) := by
   intro n
   have h₄'' : ‖A₂ (x₂') - A₂ (x₂ n)‖ = ‖- (A₂ (x₂ n) - A₂ (x₂'))‖ := by simp only [neg_sub]
   have h₄' : ‖A₂ (x₂ (n+1) - x₂ n) - A₂ (e₂ (n+1))‖ = ‖A₂ (e₂ n)‖ := by rw [ADMM.Proof.e₂]; rw[ADMM.Proof.e₂]; simp only [map_sub,sub_sub_sub_cancel_left]; rw [h₄'', norm_neg]
   have h₆ : ‖ey (n+1) - ey n‖ = (τ * ρ) * ‖(A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b)‖
      := by rw [←(Φ_isdescending_eq2' (admm := admm) (admm_kkt := admm_kkt)), norm_smul]; simp only [norm_mul, Real.norm_eq_abs,mul_eq_mul_right_iff, norm_eq_zero]
            left
            have h1: τ ≥ 0 := by rcases admm.htau with ⟨h₁, _⟩; apply le_of_lt h₁
            have h2: ρ ≥ 0 := by apply le_of_lt admm.hrho
            have h3: |τ| = τ := by apply abs_eq_self.mpr h1
            have h4: |ρ| = ρ := by apply abs_eq_self.mpr h2
            rw [h3, h4]
   symm
   calc 2 * (1/(τ*ρ) * (inner ℝ (ey (n+1)) ((ey n)-(ey (n+1)))) - (1-τ)*ρ*‖A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b‖^2 + M (n+1) - ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₂ (e₂ (n+1)))))
      _ = 2 / (τ * ρ) * (inner ℝ (ey (n+1)) ((ey n)-(ey (n+1))))
      - 2 * (1-τ) * ρ * ‖A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b‖^2
      + 2 * M (n+1)
      - 2 * ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₂ (e₂ (n+1)))) := by ring
      _ = 2 / (τ * ρ) * (1 / 2 * (‖ey (n+1)‖^2 + ‖ey n‖^2 - ‖ey (n+1) - ey n‖^2)-‖ey (n+1)‖^2)
      - 2 * (1-τ) * ρ * ‖A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b‖^2
      + 2 * M (n+1)
      - 2 * ρ * ( 1 / 2 * (‖A₂ (x₂ (n+1) - x₂ n)‖^2 + ‖A₂ (e₂ (n+1))‖^2 - ‖A₂ (x₂ (n+1) - x₂ n) - A₂ (e₂ (n+1))‖^2))
      := by nth_rw 2 [inner_eq_norm]; rw [inner_sub_right]; rw [inner_eq_norm, real_inner_self_eq_norm_sq]
      _ = 2 / (τ * ρ) * (1 / 2 * (‖ey n‖^2 - ‖ey (n+1) - ey n‖^2-‖ey (n+1)‖^2))
      - 2 * (1-τ) * ρ * ‖A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b‖^2
      + 2 * M (n+1)
      - 2 * ρ * ( 1 / 2 * (‖A₂ (x₂ (n+1) - x₂ n)‖^2 + ‖A₂ (e₂ (n+1))‖^2 - ‖A₂ (e₂ n)‖^2))
      := by rw [h₄']; ring_nf
      _ = 1 / (τ * ρ) * ((‖ey n‖^2 - ((τ * ρ) * ‖(A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b)‖)^2-‖ey (n+1)‖^2))
      - 2 * (1-τ) * ρ * ‖A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b‖^2
      + 2 * M (n+1)
      - 1 * ρ * ((‖A₂ (x₂ (n+1) - x₂ n)‖^2 + ‖A₂ (e₂ (n+1))‖^2 - ‖A₂ (e₂ n)‖^2))
      := by rw [h₆]; ring_nf
      _ = 1 / (τ * ρ) * ((‖ey n‖^2 -‖ey (n+1)‖^2)) - 1 / (τ * ρ) * (τ * ρ) ^ 2 * (‖(A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b)‖)^2
      - 2 * (1-τ) * ρ * ‖A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b‖^2
      + 2 * M (n+1)
      - 1 * ρ * ((‖A₂ (x₂ (n+1) - x₂ n)‖^2 + ‖A₂ (e₂ (n+1))‖^2 - ‖A₂ (e₂ n)‖^2))
      := by ring
      _ = 1 / (τ * ρ) * ((‖ey n‖^2 -‖ey (n+1)‖^2)) - (τ * ρ) * (‖(A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b)‖)^2
      - 2 * (1-τ) * ρ * ‖A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b‖^2
      + 2 * M (n+1)
      - 1 * ρ * ((‖A₂ (x₂ (n+1) - x₂ n)‖^2 + ‖A₂ (e₂ (n+1))‖^2 - ‖A₂ (e₂ n)‖^2))
      := by nth_rw 2 [div_eq_mul_inv]; rw [one_mul]; nth_rw 3 [pow_two]; simp
            left; rw [mul_assoc]
            nth_rw 2 [← mul_assoc]
            nth_rw 2 [← mul_assoc]
            nth_rw 2 [← mul_assoc]
            rw [inv_mul_cancel₀, one_mul]
            repeat rw [← mul_assoc]
            rw [inv_mul_cancel₀, one_mul]
            apply ne_of_gt admm.hrho
            rcases admm.htau with ⟨h₁, _⟩
            apply ne_of_gt h₁
      _ = 1/(τ*ρ) * (‖ey n‖^2 - ‖ey (n+1)‖^2)
      - (2-τ)*ρ*‖A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b‖^2
      + 2*(M (n+1))
      -ρ * ‖A₂ (x₂ (n+1) - x₂ n)‖^2
      -ρ * ‖A₂ (e₂ (n+1))‖^2
      +ρ * ‖A₂ (e₂ n)‖^2
      := by ring_nf

include admm admm_kkt in private lemma Φ_isdescending_inequ5 : ∀ n : ℕ+ , 1 / (τ * ρ) * (‖ey n‖ ^ 2 - ‖ey (n+1)‖ ^ 2)
      - (2 - τ) * ρ * ‖A₁ (x₁ (n + 1)) + A₂ (x₂ (n + 1)) - b‖ ^ 2 + 2 * M (n+1)
      - ρ * ‖A₂ (x₂ (n+1) - x₂ n)‖^2 - ρ * ‖A₂ (e₂ (n+1))‖^2 + ρ * ‖A₂ (e₂ n)‖^2 ≥ 0:= by
   intro n
   have hh := (energy_hypotheses (admm := admm) (admm_kkt := admm_kkt)) n
   have h := _root_.ADMM.energy_lower_bound (mul_ne_zero admm.htau.1.ne' admm.hrho.ne')
     (ey n) (ey (n+1)) (A₂ (e₂ n)) (A₂ (e₂ (n+1)))
     (A₁ (e₁ n) + A₂ (e₂ n)) (A₁ (e₁ (n+1)) + A₂ (e₂ (n+1))) hh.1 hh.2.1 hh.2.2
   have hD : A₂ (e₂ (n+1)) - A₂ (e₂ n) = A₂ (x₂ (n+1) - x₂ n) := by
     simp only [ADMM.Proof.e₂, map_sub]; module
   have hM : M (n+1) = ((1-τ)*ρ) * inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₁ (e₁ n) + A₂ (e₂ n)) := by
     change ((1-τ)*ρ) * inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₁ (x₁ n) + A₂ (x₂ n) - b) = _
     rw [(Φ_isdescending_eq3' (admm := admm) (admm_kkt := admm_kkt)) n]
   rw [hD] at h
   rw [hM, (Φ_isdescending_eq3 (admm := admm) (admm_kkt := admm_kkt)) (n : ℕ)]
   simp only [div_eq_mul_inv, one_mul] at h ⊢
   linarith

private lemma basic_inequ₁' (n : ℕ+) : 2 * inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₁ (x₁ n) + A₂ (x₂ n) - b)
      ≤ ‖A₂ (x₂ n - x₂ (n + 1))‖ ^ 2 + ‖A₁ (x₁ n) + A₂ (x₂ n) - b‖ ^ 2 := by
   have norm_abs:
      ‖A₂ (x₂ n - x₂ (n+1))‖^2 = ‖A₂ (x₂ (n+1) - x₂ (n))‖^2:= by
      rw[← norm_neg]
      have : -(A₂ (x₂ n - x₂ (n+1))) = A₂ (x₂ (n+1) - x₂ (n)) := by continuity
      rw [this]
   rw [←sub_nonneg];
   have : ‖A₂ (x₂ n - x₂ (n+1))‖^2
      + ‖A₁ (x₁ n) + A₂ (x₂ n) - b‖^2 - 2 * inner ℝ (A₂ (x₂ (n+1) - x₂ (n))) (A₁ (x₁ n) + A₂ (x₂ n) - b)
      = ‖A₂ (x₂ n - x₂ (n+1))‖^2 - 2 * inner ℝ (A₂ (x₂ (n+1) - x₂ (n))) (A₁ (x₁ n) + A₂ (x₂ n) - b) + ‖A₁ (x₁ n) + A₂ (x₂ n) - b‖^2
      := by ring_nf
   rw [this, norm_abs, ← norm_sub_sq_real]
   apply pow_two_nonneg

include admm in private lemma M_le  (n : ℕ+)(htau : 0 < τ ∧ τ ≤ 1 ): 2 * M (n + 1) ≤ (1 - τ) * ρ * ‖A₂ (x₂ n - x₂ (n + 1))‖^2
      + (1 - τ) * ρ * ‖A₁ (x₁ n) + A₂ (x₂ n) - b‖^2 := by
   have : (1 - τ) * ρ * ‖A₂ (x₂ n - x₂ (n + 1))‖ ^ 2
         + (1 - τ) * ρ * ‖A₁ (x₁ n) + A₂ (x₂ n) - b‖^2
         = (1 - τ) * ρ * (‖A₂ (x₂ n - x₂ (n + 1))‖ ^ 2
         + ‖A₁ (x₁ n) + A₂ (x₂ n) - b‖ ^ 2 ) := by ring
   rw [this]
   have : 2 * M (n + 1) =  (1 - τ) * ρ * ( 2 * inner ℝ (A₂ (x₂ (n + 1) - x₂ (n)))
         (A₁ (x₁ n) + A₂ (x₂ n) - b) ) := by
      dsimp [ADMM.Proof.M]
      have : (n + 1).natPred = n := rfl
      simp only [this]
      ring_nf
   rw [this]
   apply mul_le_mul_of_nonneg_left (basic_inequ₁' n)
   have : 0 ≤ 1 - τ := by linarith [htau.1]
   apply mul_nonneg
   · exact this
   linarith [admm.hrho]

include admm in private lemma τ_segment  : (0 < τ ∧ τ ≤ 1) ∨ τ > 1 := by
   rcases admm.htau with ⟨h1, _⟩
   by_cases h: τ ≤ 1
   ·  left;exact ⟨h1, h⟩
   ·  right;linarith

include admm in private lemma τ_min1_1  (h: 0 < τ ∧ τ ≤ 1) : min τ (1 + τ - τ ^ 2) = τ := by
   rcases h with ⟨h1, h2⟩
   apply min_eq_left
   have h3: τ ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg h1.le (sub_nonneg.mpr h2)]
   linarith

include admm in private lemma τ_min1_2  (h: τ > 1 ) : min τ (1 + τ - τ ^ 2) = 1 + τ - τ ^ 2 := by
   apply min_eq_right
   have : 1 < τ ^ 2 := by
      nlinarith [sq_nonneg (τ - 1)]
   linarith

include admm in private lemma τ_min2_1  (h: 0 < τ ∧ τ ≤ 1) : min 1 (1 + 1 / τ - τ ) = 1 := by
   rcases h with ⟨h1, h2⟩
   apply min_eq_left
   have h3: τ ≤ 1 / τ :=
   calc
      _ ≤ 1 := h2
      _ ≤ 1 / τ := by
         apply one_le_one_div h1 h2
   linarith

include admm in private lemma τ_min2_2  (h: τ > 1 ) : min 1 (1 + 1 / τ - τ ) = 1 + 1 / τ - τ  := by
   apply min_eq_right
   have : τ > 1 / τ :=
   calc
      _ > 1 := h
      _ > 1 / τ := by
         simpa only [one_div] using (inv_lt_one₀ (show 0 < τ by linarith)).mpr h
   linarith

include admm in private lemma τ_min3_1  (h: 0 < τ ∧ τ ≤ 1) : max (1 - τ) (1 - 1 / τ) = 1 - τ := by
   rcases h with ⟨h1, h2⟩
   apply max_eq_left
   have h3: τ ≤ 1 / τ :=
   calc
      _ ≤ 1 := h2
      _ ≤ 1 / τ := by
         apply one_le_one_div h1 h2
   linarith

include admm in private lemma τ_min3_2  (h: τ > 1) : max (1 - τ) (1 - 1 / τ) = 1 - 1 / τ  := by
   apply max_eq_right
   have : τ > 1 / τ :=
   calc
      _ > 1 := h
      _ > 1 / τ := by
         simpa only [one_div] using (inv_lt_one₀ (show 0 < τ by linarith)).mpr h
   linarith

include admm admm_kkt in private lemma Φ_isdescending : ∀ n : ℕ+, (Φ n ) - (Φ (n + 1) ) ≥ (min τ (1 + τ - τ ^ 2) )* ρ
      * ‖A₂ (x₂ n - x₂ (n + 1))‖ ^ 2 + (min 1 (1 + 1 / τ - τ )) * ρ *
      ‖A₁ (e₁ (n + 1)) + A₂ (e₂ (n + 1))‖ ^ 2 :=by

   intro n
   have hh := (energy_hypotheses (admm := admm) (admm_kkt := admm_kkt)) n
   have h := _root_.ADMM.potential_descent admm.hrho admm.htau.1
     (ey n) (ey (n+1)) (A₂ (e₂ n)) (A₂ (e₂ (n+1)))
     (A₁ (e₁ n) + A₂ (e₂ n)) (A₁ (e₁ (n+1)) + A₂ (e₂ (n+1))) hh.1 hh.2.1 hh.2.2
   have hD : A₂ (e₂ (n+1)) - A₂ (e₂ n) = A₂ (x₂ (n+1) - x₂ n) := by
     simp only [ADMM.Proof.e₂, map_sub]; module
   have hn : ‖A₂ (x₂ n - x₂ (n+1))‖ = ‖A₂ (e₂ (n+1)) - A₂ (e₂ n)‖ := by
     rw [hD]; simp only [map_sub]; exact norm_sub_rev _ _
   rw [hn]
   simpa only [ADMM.Proof.Φ, ADMM.Proof.Ψ, one_div, div_eq_mul_inv, one_mul, mul_one, mul_comm, mul_left_comm, mul_assoc] using h

include admm admm_kkt in private lemma Φ_isdescending_inequ6  (htau : 0 < τ ∧ τ ≤ 1 ): ∀ n : ℕ+,
      1 / (τ * ρ) * ‖ey n‖^2 + ρ * ‖A₂ (e₂ n)‖^2 + (1 - τ) * ρ * ‖A₁ (e₁ n) + A₂ (e₂ n)‖ ^ 2
      - (1 / (τ * ρ) * ‖ey (n+1)‖^2 + ρ * ‖A₂ (e₂ (n+1))‖ ^ 2
      + (1 -τ ) * ρ * ‖A₁ (e₁ (n+1)) + A₂ (e₂ (n+1))‖ ^ 2)
      ≥ ρ * ‖A₁ (x₁ (n + 1)) + A₂ (x₂ (n + 1)) - b‖ ^ 2 + τ * ρ * ‖A₂ (x₂ (n + 1) - x₂ n)‖^2 := by
   intro n
   have h := (Φ_isdescending (admm := admm) (admm_kkt := admm_kkt)) n
   simp only [ADMM.Proof.Φ, ADMM.Proof.Ψ,
     τ_min1_1 (admm := admm) htau, τ_min2_1 (admm := admm) htau,
     τ_min3_1 (admm := admm) htau, one_mul] at h
   have hr := (Φ_isdescending_eq3 (admm := admm) (admm_kkt := admm_kkt)) n
   have hn := norm_comm A₂ (x₂ n) (x₂ (n+1))
   rw [hr, ←hn]
   linarith only [h]

private lemma basic_inequ₂ (n : ℕ+) : - 2 * inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₁ (x₁ n) + A₂ (x₂ n) - b)
      ≤ τ * ‖A₂ (x₂ (n+1) - x₂ n)‖^2 + 1 / τ * ‖A₁ (x₁ n) + A₂ (x₂ n) - b‖ ^ 2 := by
   have hc := real_inner_le_norm (-(A₂ (x₂ (n+1) - x₂ n)))
      (A₁ (x₁ n) + A₂ (x₂ n) - b)
   simp only [inner_neg_left, norm_neg] at hc
   have hy := two_mul_le_add_mul_sq (a := ‖A₂ (x₂ (n+1) - x₂ n)‖)
      («b» := ‖A₁ (x₁ n) + A₂ (x₂ n) - b‖) admm.htau.1
   simp only [one_div]
   linarith

include admm admm_kkt in private lemma Φ_isdescending_inequ7  (htau : 1 < τ ): ∀ n : ℕ+, 1 / (τ * ρ) * ‖ey n‖ ^ 2 + ρ * ‖A₂ (e₂ n)‖ ^ 2
      + (1 - 1 / τ) * ρ * ‖A₁ (e₁ n) + A₂ (e₂ n)‖^2 -
      (1 / (τ * ρ) * ‖ey (n + 1)‖^ 2 + ρ * ‖A₂ (e₂ (n + 1))‖^2
      + (1 - 1 / τ) * ρ * ‖A₁ (e₁ (n + 1)) + A₂ (e₂ (n + 1))‖^2)
      ≥ (1 + 1 / τ - τ) * ρ * ‖A₁ (x₁ (n + 1)) + A₂ (x₂ (n + 1)) - b‖^2
      + (1 + τ - τ ^ 2) * ρ * ‖A₂ (x₂ (n+1) - x₂ n)‖^2 := by
   intro n
   have h := (Φ_isdescending (admm := admm) (admm_kkt := admm_kkt)) n
   simp only [ADMM.Proof.Φ, ADMM.Proof.Ψ,
     τ_min1_2 (admm := admm) htau, τ_min2_2 (admm := admm) htau,
     τ_min3_2 (admm := admm) htau, one_mul] at h
   have hr := (Φ_isdescending_eq3 (admm := admm) (admm_kkt := admm_kkt)) n
   have hn := norm_comm A₂ (x₂ n) (x₂ (n+1))
   rw [hr, ←hn]
   linarith only [h]

/- ADMMAsymptotic proof stage. -/

include admm in private lemma nonneg_prime : 1 + τ - τ ^ 2 > 0 := by
  have ht := admm.htau.1
  have hu := admm.htau.2
  have hs : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 := Real.sqrt_nonneg (5 : ℝ)
  have hs1 : 1 < Real.sqrt 5 := by nlinarith
  have hprod := mul_pos (show 0 < (1 + Real.sqrt 5) / 2 - τ by linarith)
    (show 0 < (1 + Real.sqrt 5) / 2 + τ - 1 by linarith)
  nlinarith

include admm admm_kkt in private lemma nonneg₁ : min τ (1 + τ - τ ^ 2) > 0 := by
   rcases admm.htau with ⟨h1, _⟩
   have h2 : 1 + τ - τ ^ 2 > 0 := (nonneg_prime (admm := admm))
   apply lt_min h1 h2

include admm admm_kkt in private lemma nonneg₂ : min 1 (1 + 1 / τ - τ) > 0 := by
  apply lt_min one_pos
  have heq : 1 + 1 / τ - τ = (1 + τ - τ ^ 2) / τ := by
    field_simp [admm.htau.1.ne']; ring
  rw [heq]
  exact div_pos (nonneg_prime (admm := admm)) admm.htau.1

include admm admm_kkt in private lemma Φ₁_nonneg :
∀ n : ℕ+ , 0 ≤ (min τ (1 + τ - τ ^ 2) ) * ρ * ‖A₂ (x₂ n - x₂ (n + 1))‖ ^ 2 := by
   intro n
   have ha: 0 < (min τ (1 + τ - τ ^ 2) ) * ρ := by
      apply mul_pos (nonneg₁ (admm := admm) (admm_kkt := admm_kkt)) admm.hrho
   have ha': 0 ≤ (min τ (1 + τ - τ ^ 2) ) * ρ := by apply le_of_lt ha
   have hb: 0 ≤ ‖A₂ (x₂ n - x₂ (n + 1))‖ ^ 2 := by apply sq_nonneg
   apply mul_nonneg ha' hb

include admm admm_kkt in private lemma Φ₂_nonneg :
∀ n : ℕ+ ,  0 ≤ (min 1 (1 + 1 / τ - τ )) * ρ * ‖A₁ (e₁ (n + 1)) + A₂ (e₂ (n + 1))‖ ^ 2 := by
   intro n
   have ha: 0 < (min 1 (1 + 1 / τ - τ )) * ρ := by
      apply mul_pos (nonneg₂ (admm := admm) (admm_kkt := admm_kkt)) admm.hrho
   have ha': 0 ≤ (min 1 (1 + 1 / τ - τ )) * ρ := by apply le_of_lt ha
   have hb: 0 ≤ ‖A₁ (e₁ (n + 1)) + A₂ (e₂ (n + 1))‖ ^ 2 := by apply sq_nonneg
   apply mul_nonneg ha' hb

include admm admm_kkt in private lemma big_is_ge_zero : ∀ n : ℕ+,
(min τ (1 + τ - τ ^ 2)) * ρ * ‖A₂ (x₂ n - x₂ (n + 1))‖ ^ 2
+ (min 1 (1 + 1 / τ - τ)) * ρ * ‖A₁ (e₁ (n + 1)) + A₂ (e₂ (n + 1))‖ ^ 2
≥ 0 := by
   intro n
   have h1 :=(Φ₁_nonneg (admm := admm) (admm_kkt := admm_kkt)) n
   have h2 :=(Φ₂_nonneg (admm := admm) (admm_kkt := admm_kkt)) n
   apply add_nonneg h1 h2

include admm admm_kkt in private lemma Φ_is_monotone : ∀ n : ℕ+, Φ n ≥ Φ (n+1) := by
   intro n
   let c := (min τ (1 + τ - τ ^ 2)) * ρ * ‖A₂ (x₂ n - x₂ (n + 1))‖ ^ 2
          + (min 1 (1 + 1 / τ - τ)) * ρ * ‖A₁ (e₁ (n + 1)) + A₂ (e₂ (n + 1))‖ ^ 2
   have h : c ≥ 0 := by apply (big_is_ge_zero (admm := admm) (admm_kkt := admm_kkt))
   have h' : (Φ n) - (Φ (n + 1)) ≥ 0 := by
      calc
         _ ≥ c := by apply (Φ_isdescending (admm := admm) (admm_kkt := admm_kkt))
         _ ≥ 0 := by apply h
   linarith [h']

include admm in private lemma nonneg₃ : max (1 - τ) (1 - 1 / τ) ≥ 0 := by
  rcases le_or_gt τ 1 with hs | hs
  · exact le_trans (sub_nonneg.mpr hs) (le_max_left _ _)
  · have hi : τ⁻¹ ≤ 1 := (inv_le_one₀ admm.htau.1).mpr hs.le
    exact le_trans (by simpa only [one_div] using sub_nonneg.mpr hi) (le_max_right _ _)

include admm admm_kkt in
/-- The nonnegative potential controls its multiplier and second-image components.
The estimate is shared at each explicitly supplied center. -/
private theorem potential_component_bounds (n : ℕ) :
    0 ≤ Φ n ∧ (1/(τ*ρ))*‖ey n‖^2 ≤ Φ n ∧ ρ*‖A₂ (e₂ n)‖^2 ≤ Φ n := by
  have hy : 0 ≤ (1/(τ*ρ))*‖ey n‖^2 :=
    mul_nonneg (div_nonneg zero_le_one (mul_pos admm.htau.1 admm.hrho).le) (sq_nonneg _)
  have hz : 0 ≤ ρ*‖A₂ (e₂ n)‖^2 := mul_nonneg admm.hrho.le (sq_nonneg _)
  have hr : 0 ≤ max (1-τ) (1-1/τ)*ρ*‖A₁ (e₁ n)+A₂ (e₂ n)‖^2 :=
    mul_nonneg (mul_nonneg (nonneg₃ (admm := admm)) admm.hrho.le) (sq_nonneg _)
  dsimp only [ADMM.Proof.Φ, ADMM.Proof.Ψ]
  exact ⟨by linarith only [hy,hz,hr],by linarith only [hy,hz,hr],by linarith only [hy,hz,hr]⟩

include admm admm_kkt in private lemma Φ_is_nonneg : ∀ n : ℕ , Φ n ≥ 0 := by
   intro n
   exact (potential_component_bounds (admm := admm) (admm_kkt := admm_kkt) n).1

include admm admm_kkt in private lemma Φ_sub_nonneg : ∀ n : ℕ+ , 0 ≤ (Φ n) - (Φ (n + 1)) := by
   intro n
   have h := (big_is_ge_zero (admm := admm) (admm_kkt := admm_kkt)) n
   apply le_trans
   · apply h
   · apply (Φ_isdescending (admm := admm) (admm_kkt := admm_kkt))

include admm admm_kkt in private lemma Φ_Summable₁'  :
      ∃ (c : ℝ) , ∀ (n : ℕ), ∑ i ∈ Finset.range n, ((Φ i.succ ) - (Φ (i.succ + 1))) ≤ c := by
  refine ⟨Φ 1, fun n => ?_⟩
  simp only [Nat.succ_eq_add_one]
  rw [Finset.sum_range_sub' (f := fun i => Φ (i+1))]
  exact sub_le_self _ ((Φ_is_nonneg (admm := admm) (admm_kkt := admm_kkt)) (n+1))

include admm admm_kkt in private lemma Φ_isSummable  : Summable (fun n : ℕ => (Φ (n+1) ) - (Φ (n+1 + 1))) := by
   rcases (Φ_Summable₁' (admm := admm) (admm_kkt := admm_kkt))  with ⟨c , hn⟩
   apply summable_of_sum_range_le (c:=c)
   intro n
   have :n + 1 > 0 := by linarith
   apply (Φ_sub_nonneg (admm := admm) (admm_kkt := admm_kkt)) (n + 1).toPNat'
   exact hn
end Proof
end Hilbert
end ADMM

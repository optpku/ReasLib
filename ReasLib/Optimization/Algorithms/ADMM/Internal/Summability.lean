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
import all ReasLib.Optimization.Algorithms.ADMM.Internal.Energy

/-!
# Summability and boundedness along convex ADMM orbits

Summing the descent inequalities proves square summability of the
feasibility residual and of successive second-block differences after
applying the constraint operator. Both sequences therefore tend to zero.

The same potential bounds the multiplier error and the image of the
second-block error. Boundedness of the residual then gives boundedness
of the first-block error in the image of its constraint operator.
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

private theorem summable_of_nonneg_of_le {β : Type*} {f : β → ℝ} {g : β → ℝ}
(hg : ∀ (n : β), 0 ≤ g n) (hgf : ∀ (n : β), g n ≤ f n) (hf : Summable f) :
Summable g:=by
  exact Summable.of_nonneg_of_le hg hgf hf

include admm admm_kkt in private lemma Φ_inequ₁  (m : ℕ+):
      (min 1 (1 + 1 / τ - τ )) * ρ * ‖A₁ (e₁ (m+1)) + A₂ (e₂ (m+1))‖ ^ 2 ≤ Φ m - Φ (m + 1) := by
   calc (min 1 (1 + 1 / τ - τ )) * ρ * ‖A₁ (e₁ (m+1)) + A₂ (e₂ (m+1))‖ ^ 2
      _≤ (min τ (1 + τ - τ ^ 2) )* ρ * ‖A₂ ((x₂ m )- x₂ (m + 1))‖ ^ 2
       + (min 1 (1 + 1 / τ - τ )) * ρ * ‖A₁ (e₁ (m + 1)) + A₂ (e₂ (m + 1))‖ ^ 2:=by
         simp only [one_div, le_add_iff_nonneg_left]
         exact (Φ₁_nonneg (admm := admm) (admm_kkt := admm_kkt)) m
      _≤ Φ m - Φ (m + 1) := by apply (Φ_isdescending (admm := admm) (admm_kkt := admm_kkt))

include admm admm_kkt in private lemma Summable₁'  :
      ∀ (n : ℕ), (fun n => (min 1 (1 + 1 / τ - τ )) * ρ * ‖A₁ (e₁ (n+2)) + A₂ (e₂ (n+2))‖^2)  n
      ≤ (fun n : ℕ => (Φ (n+1) ) - (Φ (n+1 + 1))) n :=by
   intro n
   simp only
   let m := (n+1).toPNat'
   show (min 1 (1 + 1 / τ - τ )) * ρ * ‖A₁ (e₁ (m+1)) + A₂ (e₂ (m+1))‖ ^ 2 ≤ Φ m - Φ (m + 1)
   apply (Φ_inequ₁ (admm := admm) (admm_kkt := admm_kkt))

include admm admm_kkt in private lemma Summable₁  : Summable (fun n => ‖A₁ (e₁ n) + A₂ (e₂ n)‖^2) :=by
   let φn := fun n => ‖A₁ (e₁ n) + A₂ (e₂ n)‖ ^ 2
   let φnsucc := fun n => (φn (n+2))
   show Summable φn
   rw[← summable_nat_add_iff 2]
   show Summable (fun n => φnsucc n)
   have φn_ge_zero': ∀ n , (min 1 (1 + 1 / τ - τ )) * ρ * φnsucc n ≥ 0 :=by
      intro n
      apply (Φ₂_nonneg (admm := admm) (admm_kkt := admm_kkt)) (n+1).toPNat'
   have h : (min 1 (1 + 1 / τ - τ )) * ρ ≠ 0 := by
      linarith [mul_pos (nonneg₂ (admm := admm) (admm_kkt := admm_kkt)) admm.hrho]
   rw[← summable_mul_left_iff h]
   exact Real.summable_of_nonneg_of_le_sub
     (V := fun n => Φ (n+1)) (L := 0) (fun n => (Φ_is_nonneg (admm := admm) (admm_kkt := admm_kkt)) (n+1))
     φn_ge_zero' (Summable₁' (admm := admm) (admm_kkt := admm_kkt)) 

include admm admm_kkt in private lemma  Φ_inequ₂  (m : ℕ+) :
      (min τ (1 + τ - τ ^ 2)) * ρ * ‖A₂ (x₂ (m + 1) - x₂ m)‖^2 ≤ Φ m - Φ (m + 1) := by
   calc (min τ (1 + τ - τ ^ 2)) * ρ * ‖A₂ (x₂ (m + 1) - x₂ m)‖^2
      _≤ (min τ (1 + τ - τ ^ 2) )* ρ * ‖A₂ ((x₂ m )- x₂ (m + 1))‖ ^ 2
       + (min 1 (1 + 1 / τ - τ )) * ρ * ‖A₁ (e₁ (m + 1)) + A₂ (e₂ (m + 1))‖ ^ 2:=by
         rw[norm_comm A₂ (x₂ (m + 1)) (x₂ m)]
         simp only [map_sub, le_add_iff_nonneg_right]
         exact (Φ₂_nonneg (admm := admm) (admm_kkt := admm_kkt)) m
      _≤ Φ m - Φ (m + 1) := by apply (Φ_isdescending (admm := admm) (admm_kkt := admm_kkt))

include admm admm_kkt in private lemma Summable₂'  :
      ∀ (n : ℕ), (fun n =>(min τ (1 + τ - τ ^ 2)) * ρ * ‖A₂ (x₂ (n + 1+ 1) - x₂ (n+1))‖^2) n
      ≤ (fun n : ℕ => (Φ (n+1) ) - (Φ (n+1 + 1))) n :=by
   intro n
   simp only
   let m := (n+1).toPNat'
   show (min τ (1 + τ - τ ^ 2)) * ρ * ‖A₂ (x₂ (m + 1) - x₂ m)‖^2 ≤ Φ m - Φ (m + 1)
   apply (Φ_inequ₂ (admm := admm) (admm_kkt := admm_kkt))

-- variable 

include admm admm_kkt in private lemma Summable₂ : Summable (fun n => ‖A₂ (x₂ (n + 1) - x₂ n)‖^2) :=by
   let φn := fun n => ‖A₂ (x₂ (n + 1) - x₂ n)‖^2
   let φnsucc := fun n => (φn (n+1))
   show Summable φn
   rw[← summable_nat_add_iff 1]
   show Summable (fun n => φnsucc n)
   have φn_ge_zero : ∀ n ,(min τ (1 + τ - τ ^ 2) )* ρ * φnsucc n ≥ 0 :=by
      intro n
      simp only [φnsucc , φn]
      rw[norm_comm A₂ (x₂ (n + 1 + 1)) (x₂ (n + 1))]
      apply (Φ₁_nonneg (admm := admm) (admm_kkt := admm_kkt)) (n+1).toPNat'
   have h : (min τ (1 + τ - τ ^ 2)) * ρ ≠ 0 := by
      linarith [mul_pos (nonneg₁ (admm := admm) (admm_kkt := admm_kkt)) admm.hrho]
   rw[← summable_mul_left_iff h]
   exact Real.summable_of_nonneg_of_le_sub
     (V := fun n => Φ (n+1)) (L := 0) (fun n => (Φ_is_nonneg (admm := admm) (admm_kkt := admm_kkt)) (n+1))
     φn_ge_zero (Summable₂' (admm := admm) (admm_kkt := admm_kkt)) 

include admm admm_kkt in private lemma square_converge_zero₁   (h : Tendsto (fun n => ‖A₁ (e₁ n) + A₂ (e₂ n)‖ ^ 2)  atTop (𝓝 0)) :
   Tendsto (fun n => ‖A₁ (e₁ n) + A₂ (e₂ n)‖)  atTop (𝓝 0) := by
   have : Tendsto (fun n => √((‖A₁ (e₁ n) + A₂ (e₂ n)‖)^2))  atTop (𝓝 √0) := by apply Filter.Tendsto.sqrt h
   rw [Real.sqrt_zero] at this; simp at this; exact this

-- ‖A₁ (e₁ n) + A₂ (e₂ n)‖ → 0

include admm admm_kkt in private lemma converge_zero₁  : Tendsto (fun n => ‖A₁ (e₁ n) + A₂ (e₂ n)‖)  atTop (𝓝 0) := by
   have : Tendsto (fun n => ‖A₁ (e₁ n) + A₂ (e₂ n)‖ ^ 2)  atTop (𝓝 0) := by apply Summable.tendsto_atTop_zero (Summable₁ (admm := admm) (admm_kkt := admm_kkt))
   apply (square_converge_zero₁ (admm := admm) (admm_kkt := admm_kkt)) this

-- ‖A₁ (x₁ n) + A₂ (x₂ n) - b‖ → 0

include admm admm_kkt in private lemma converge_zero₂  : Tendsto (fun n => ‖A₁ (x₁ n) + A₂ (x₂ n) - b‖)  atTop (𝓝 0) := by
   have eq : (fun n => ‖A₁ (e₁ n) + A₂ (e₂ n)‖) = (fun n => ‖A₁ (x₁ n) + A₂ (x₂ n) - b‖) := by
      funext n
      have : A₁ (e₁ n) + A₂ (e₂ n) = A₁ (x₁ n) + A₂ (x₂ n) - b := by
         rw [ADMM.Proof.e₁, ADMM.Proof.e₂]; simp
         calc
            _ = A₁ (x₁ n) + A₂ (x₂ n) - ((A₁ x₁') + (A₂ x₂')) := by rw [sub_add_sub_comm]
            _ = A₁ (x₁ n) + A₂ (x₂ n) - b + b - ((A₁ x₁') + (A₂ x₂')) := by rw [sub_add_cancel]
            _ = A₁ (x₁ n) + A₂ (x₂ n) - b := by rw [Satisfaction_ofthekkt.eq]; simp
      rw [this]
   rw [← eq]
   exact (converge_zero₁ (admm := admm) (admm_kkt := admm_kkt))

-- with the square norm of A₂ (x₂ (n + 1) - x₂ n) → 0, we can infer that the norm of A₂ (x₂ (n + 1) - x₂ n) also → 0

include admm in private lemma square_converge_zero₃  (h : Tendsto (fun n => ‖A₂ (x₂ (n + 1) - x₂ n)‖ ^ 2)  atTop (𝓝 0)) :
   Tendsto (fun n => ‖A₂ (x₂ (n + 1) - x₂ n)‖)  atTop (𝓝 0) := by
   have : Tendsto (fun n => √((‖A₂ (x₂ (n + 1) - x₂ n)‖)^2))  atTop (𝓝 √0) := by apply Filter.Tendsto.sqrt h
   rw [Real.sqrt_zero] at this; simp [Real.sqrt_sq] at this; simp; exact this

-- the norm of A₂ (x₂ (n + 1) - x₂ n) → 0

include admm admm_kkt in private lemma converge_zero₃   : Tendsto (fun n => ‖A₂ (x₂ (n + 1) - x₂ n)‖)  atTop (𝓝 0) := by
   have : Tendsto (fun n => ‖A₂ (x₂ (n + 1) - x₂ n)‖ ^ 2)  atTop (𝓝 0) := by
      apply Summable.tendsto_atTop_zero (Summable₂ (admm := admm) (admm_kkt := admm_kkt))
   apply (square_converge_zero₃ (admm := admm)) this

-- A₁ (e₁ n) + A₂ (e₂ n) → 0 (Note that this lemma is without the norm)

include admm admm_kkt in private lemma Seq_converge_zero₁  : Tendsto (fun n => A₁ (e₁ n) + A₂ (e₂ n))  atTop (𝓝 0) := by
   apply tendsto_zero_iff_norm_tendsto_zero.2 (converge_zero₁ (admm := admm) (admm_kkt := admm_kkt))

-- A₁ (x₁ n) + A₂ (x₂ n) - b → 0

include admm admm_kkt in private lemma Seq_converge_zero₂  : Tendsto (fun n => A₁ (x₁ n) + A₂ (x₂ n) - b)  atTop (𝓝 0) := by
   apply tendsto_zero_iff_norm_tendsto_zero.2 (converge_zero₂ (admm := admm) (admm_kkt := admm_kkt))

-- A₂ (x₂ (n + 1) - x₂ n) → 0

include admm admm_kkt in private lemma Seq_converge_zero₃  : Tendsto (fun n => A₂ (x₂ (n + 1) - x₂ n))  atTop (𝓝 0) := by
   apply tendsto_zero_iff_norm_tendsto_zero.2 (converge_zero₃ (admm := admm) (admm_kkt := admm_kkt))

-- A₁ (e₁ (φ₁ n)) + A₂ (e₂ (φ₁ n)) → 0

/- ADMMBounded proof stage. -/

private lemma inSet {X : Type*} ( f : ℕ → X ) : ∀ n : ℕ , f n ∈ range f := by
   intro n;use n

include admm admm_kkt in private lemma Φ_bd_above : ∃ C : ℝ, ∀ n : ℕ, Φ n < C := by
   let C := Max.max ((Φ 0) + 1) ((Φ 1) + 1); use C; intro n
   induction' n with k h
   ·  have : Φ 0 < (Φ 0) + 1 := by linarith
      apply lt_max_iff.2
      left; exact this
   ·  by_cases hh : k = 0
      ·  rw [hh,zero_add]
         apply lt_max_iff.2
         right; linarith
      ·  push Not at hh
         have k_pos : k > 0 := by apply Nat.pos_of_ne_zero hh
         have : (Φ) (k.toPNat k_pos) ≥ (Φ) ((k.toPNat k_pos ) + 1) := by
            apply (Φ_is_monotone (admm := admm) (admm_kkt := admm_kkt))
         have h' : Φ (k.toPNat k_pos) < C := by apply h
         show Φ ((k.toPNat k_pos) + 1) < C
         linarith

include admm admm_kkt in private lemma Φ_isBounded'  : ∃ (r : ℝ), (range Φ) ⊆ ball 0 r := by
   rcases (Φ_bd_above (admm := admm) (admm_kkt := admm_kkt)) with ⟨C,bd⟩
   use C; intro x hx; simp; rw [range] at hx; simp at hx
   rcases hx with ⟨n,eq⟩; rw [← eq, abs_eq_self.2]; exact bd n
   apply (Φ_is_nonneg (admm := admm) (admm_kkt := admm_kkt))

include admm admm_kkt in private lemma Φ_isBounded : IsBounded (range Φ) := (isBounded_iff_subset_ball 0).2  (Φ_isBounded' (admm := admm) (admm_kkt := admm_kkt))

include admm admm_kkt in private lemma ey_isBounded' : ∃ (r : ℝ), (range ey) ⊆ ball 0 r := by
   obtain ⟨C,hC⟩ := Φ_bd_above (admm := admm) (admm_kkt := admm_kkt)
   refine ⟨Real.sqrt (τ*ρ*C),?_⟩
   rintro x ⟨n,rfl⟩
   rw [Metric.mem_ball,dist_zero_right]
   have hp : 0 < τ*ρ := mul_pos admm.htau.1 admm.hrho
   have h := (potential_component_bounds (admm := admm) (admm_kkt := admm_kkt) n).2.1
   have hd : ‖ey n‖^2/(τ*ρ) ≤ Φ n := by
     simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul,mul_one] using h
   have hs : ‖ey n‖^2 ≤ τ*ρ*Φ n := by
     simpa only [mul_comm] using (div_le_iff₀ hp).mp hd
   have hh := hs.trans_lt (mul_lt_mul_of_pos_left (hC n) hp)
   simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_lt_sqrt (sq_nonneg ‖ey n‖) hh

include admm admm_kkt in private lemma ey_isBounded : IsBounded (range ey ) := (isBounded_iff_subset_ball 0).2  (ey_isBounded' (admm := admm) (admm_kkt := admm_kkt))

include admm admm_kkt in private lemma unfold_Φ : ∀ n, ‖Φ n‖ = ‖1 / (τ * ρ) * ‖ey n‖ ^ 2
+ ρ * ‖A₂ (e₂ n)‖ ^ 2
+ max (1 - τ) (1 - 1 / τ) * ρ * ‖A₁ (e₁ n) + A₂ (e₂ n)‖ ^ 2‖ := by
   unfold ADMM.Proof.Φ ADMM.Proof.Ψ
   simp

private lemma tau_pos : 0 < τ := by apply admm.htau.1

private lemma rho_pos : 0 < ρ := by exact admm.hrho

private lemma zero_le_tau_mul_rho : 0 ≤ τ * ρ := by
   have h : 0 < τ * ρ := by exact mul_pos tau_pos rho_pos
   apply le_of_lt h

include admm admm_kkt in private lemma max_tau_nonneg : 0 ≤ max (1 - τ) (1 - 1 / τ) := by
   apply (nonneg₃ (admm := admm))

include admm admm_kkt in private lemma max_tau_mul_nonneg :∀ n, 0 ≤ max (1 - τ) (1 - 1 / τ) * ρ * ‖A₁ (e₁ n) + A₂ (e₂ n)‖ ^ 2 :=by
   intro n
   apply mul_nonneg
   · apply mul_nonneg
      (max_tau_nonneg (admm := admm) (admm_kkt := admm_kkt)); apply le_of_lt rho_pos
   · apply pow_nonneg; simp

include admm admm_kkt in private lemma ineq1 : ∀ n, ρ * ‖A₂ (e₂ n)‖ ^ 2 ≤ ‖Φ n‖ := by
   intro n
   have h := potential_component_bounds (admm := admm) (admm_kkt := admm_kkt) n
   rw [Real.norm_of_nonneg h.1]
   exact h.2.2

include admm admm_kkt in private lemma Φn_isBounded : ∃ r_Φ , ∀ n, ‖Φ n‖ < r_Φ := by
   have hΦ : ∃ r_Φ, range Φ ⊆ Metric.ball 0 r_Φ := by apply (Φ_isBounded' (admm := admm) (admm_kkt := admm_kkt))
   rcases hΦ with ⟨r_Φ, hΦ⟩
   use r_Φ
   intro n
   have h0 : Φ n ∈ range Φ := by use n
   have h_in_ball : Φ n ∈ Metric.ball 0 r_Φ := by
      apply hΦ h0
   rw [Metric.mem_ball, dist_zero_right] at h_in_ball
   exact h_in_ball

include admm admm_kkt in private lemma A₂e₂_isBounded' : ∃ (r : ℝ), (range (A₂ ∘ e₂) ) ⊆ ball 0 r := by
   obtain ⟨C,hC⟩ := Φ_bd_above (admm := admm) (admm_kkt := admm_kkt)
   refine ⟨Real.sqrt (C/ρ),?_⟩
   rintro x ⟨n,rfl⟩
   rw [Metric.mem_ball,dist_zero_right]
   change ‖A₂ (e₂ n)‖ < Real.sqrt (C/ρ)
   have h := (potential_component_bounds (admm := admm) (admm_kkt := admm_kkt) n).2.2
   have hs : ‖A₂ (e₂ n)‖^2 < C/ρ := (lt_div_iff₀ admm.hrho).mpr
     (by simpa only [mul_comm] using h.trans_lt (hC n))
   simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_lt_sqrt (sq_nonneg ‖A₂ (e₂ n)‖) hs

include admm admm_kkt in private lemma A₂e₂_isBounded : IsBounded (range (A₂ ∘ e₂) ) :=
   (isBounded_iff_subset_ball 0).2 (A₂e₂_isBounded' (admm := admm) (admm_kkt := admm_kkt))

include admm admm_kkt in private lemma ineq2 : 0 < min 1 (1 + 1 / τ - τ ) * ρ := by apply mul_pos (nonneg₂ (admm := admm) (admm_kkt := admm_kkt)) admm.hrho

include admm admm_kkt in private lemma A₁e₁_A₂e₂_isBounded' : ∃ (r : ℝ), (range (A₁ ∘ e₁ + A₂ ∘ e₂) ) ⊆ ball 0 r := by
  exact (isBounded_iff_subset_ball 0).mp
    (isBounded_range_of_tendsto (fun n => A₁ (e₁ n) + A₂ (e₂ n)) (Seq_converge_zero₁ (admm := admm) (admm_kkt := admm_kkt)))

include admm admm_kkt in private lemma A₁e₁_A₂e₂_isBounded : IsBounded (range (A₁ ∘ e₁ + A₂ ∘ e₂) ) :=
   (isBounded_iff_subset_ball 0).2 (A₁e₁_A₂e₂_isBounded' (admm := admm) (admm_kkt := admm_kkt))

include admm admm_kkt in private lemma A₁e₁_isBounded' : ∃ (r : ℝ), range (A₁ ∘ e₁) ⊆ ball 0 r := by

   have h_A₂e₂ : ∃ r1, range (A₂ ∘ e₂) ⊆ ball 0 r1 := by apply (A₂e₂_isBounded' (admm := admm) (admm_kkt := admm_kkt))
   rcases h_A₂e₂ with ⟨r1, h_A₂e₂⟩

   have h_A₁e₁_A₂e₂ : ∃ r2, range (A₁ ∘ e₁ + A₂ ∘ e₂) ⊆ ball 0 r2 := by apply (A₁e₁_A₂e₂_isBounded' (admm := admm) (admm_kkt := admm_kkt))
   rcases h_A₁e₁_A₂e₂ with ⟨r2, h_A₁e₁_A₂e₂⟩

   let r := r1 + r2
   have hr : r = r1 + r2 := by rfl
   use r

   intros x hx
   rcases hx with ⟨n, rfl⟩

   have h : ‖A₁ (e₁ n) + A₂ (e₂ n)‖ + ‖A₂ (e₂ n)‖ < r1 + r2 := by
      have ha : ‖A₂ (e₂ n)‖ < r1 := by
         have haa : A₂ (e₂ n) ∈ range (A₂ ∘ e₂) := by use n; simp
         have ha_in_ball : A₂ (e₂ n) ∈ Metric.ball 0 r1 := by apply h_A₂e₂ haa
         rw [Metric.mem_ball, dist_zero_right] at ha_in_ball
         exact ha_in_ball
      have hb : ‖A₁ (e₁ n) + A₂ (e₂ n)‖ < r2 := by
         have hbb : A₁ (e₁ n) + A₂ (e₂ n) ∈ range (A₁ ∘ e₁ + A₂ ∘ e₂) := by use n; simp
         have hb_in_ball : A₁ (e₁ n) + A₂ (e₂ n) ∈ Metric.ball 0 r2 := by apply h_A₁e₁_A₂e₂ hbb
         rw [Metric.mem_ball, dist_zero_right] at hb_in_ball
         exact hb_in_ball
      linarith

   have h_ineq : ‖A₁ (e₁ n)‖ ≤ ‖A₁ (e₁ n) + A₂ (e₂ n)‖ + ‖A₂ (e₂ n)‖ := by apply norm_le_add_norm_add

   have h_norm : ‖A₁ (e₁ n)‖ < r := by
      calc ‖A₁ (e₁ n)‖
         _ ≤ ‖A₁ (e₁ n) + A₂ (e₂ n)‖ + ‖A₂ (e₂ n)‖ := h_ineq
         _ < r1 + r2 := h
         _ = r := hr

   have h_dist : dist (A₁ (e₁ n)) 0 < r := by
      rw[← sub_zero (A₁ (e₁ n))] at h_norm
      rw[SeminormedAddGroup.dist_eq (A₁ (e₁ n)) 0]
      simpa only [sub_zero, add_zero, norm_neg] using h_norm

   rw [← Metric.mem_ball] at h_dist
   apply h_dist

include admm admm_kkt in private lemma A₁e₁_isBounded : IsBounded (range (A₁ ∘ e₁) ) :=
   (isBounded_iff_subset_ball 0).2 (A₁e₁_isBounded' (admm := admm) (admm_kkt := admm_kkt))
end Proof
end Hilbert
end ADMM

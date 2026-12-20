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

/-!
# Subgradient and energy estimates for convex ADMM

The estimates use errors measured from a KKT point and two quadratic
potentials. The first potential controls the multiplier error and the
image of the second-block error. The second adds a weighted squared
feasibility residual.

The block minimization conditions supply subgradients at the iterates.
Monotonicity against the KKT subgradients and between successive
second-block subgradients bounds the cross terms in the energy descent
calculation.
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

-- variable 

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
private lemma Satisfaction_ofthekkt : Convex_KKT x₁' x₂' y' admm := admm_kkt.h

--误差变量

private def e₁  : ℕ → E₁ := fun n => (x₁ n) - x₁'

local notation "e₁" => ADMM.Proof.e₁ (admm := admm) (admm_kkt := admm_kkt)

private def e₂  : ℕ → E₂ := fun n => (x₂ n) - x₂'

local notation "e₂" => ADMM.Proof.e₂ (admm := admm) (admm_kkt := admm_kkt)

private def ey  : ℕ → F :=  fun n => (y  n) - y'

--辅助变量
--这里定义域需要是非0自然数
local notation "ey" => ADMM.Proof.ey (admm := admm) (admm_kkt := admm_kkt)

private def u : ℕ+ → E₁ :=
fun n => - A₁† (y n + (( 1 - τ) * ρ ) • (A₁ (e₁ n) + A₂ (e₂ n)) + ρ • (A₂ (x₂ ((n : ℕ) - 1) - x₂ n)))

local notation "u" => ADMM.Proof.u (admm := admm) (admm_kkt := admm_kkt)

private def v : ℕ → E₂ :=
fun n => - A₂† (y n + (( 1 - τ) * ρ ) • (A₁ (e₁ n) + A₂ (e₂ n)))

local notation "v" => ADMM.Proof.v (admm := admm) (admm_kkt := admm_kkt)

private def Ψ : ℕ → ℝ  := fun n => 1 / ( τ * ρ ) * ‖ey n‖^2 + ρ * ‖A₂ (e₂ n)‖ ^ 2

local notation "Ψ" => ADMM.Proof.Ψ (admm := admm) (admm_kkt := admm_kkt)

private def Φ : ℕ → ℝ  := fun n => (Ψ n) + ((max (1 - τ) (1 - 1 / τ)) * ρ ) * ‖A₁ (e₁ n) + A₂ (e₂ n)‖ ^2

local notation "Φ" => ADMM.Proof.Φ (admm := admm) (admm_kkt := admm_kkt)

private def υ  : ℕ → F  :=
   fun n => (y n) + ((1 - τ) * ρ) • (A₁ (x₁ n) + A₂ (x₂ n) - b)

local notation "υ" => ADMM.Proof.υ (admm := admm)

private def M  : ℕ+ → ℝ  :=
   fun n => ((1 - τ) * ρ) * (inner ℝ (A₂ ((x₂ n) - (x₂ n.natPred))) (A₁ (x₁ n.natPred) + A₂ (x₂ n.natPred) - b))

local notation "M" => ADMM.Proof.M (admm := admm)

include admm in private lemma f₁_continuous [FiniteDimensional ℝ E₁] : ContinuousOn f₁ univ :=
   ConvexOn.continuousOn isOpen_univ admm.cf₁

include admm in private lemma f₂_continuous [FiniteDimensional ℝ E₂] : ContinuousOn f₂ univ :=
   ConvexOn.continuousOn isOpen_univ admm.cf₂

/- ADMMBlock proof stage. -/

include admm in private lemma ADMM_iter_process₁ : ∀ n : ℕ+ ,
      ( - A₁† (y (n - 1)) - ρ • (A₁† (A₁ (x₁ n) + A₂ (x₂ (n - 1)) - b))) ∈ SubderivAt f₁ (x₁ n) := by
  intro n
  let k : ℕ := (n : ℕ) - 1
  have hk : k + 1 = (n : ℕ) := Nat.sub_add_cancel (show 1 ≤ (n : ℕ) from n.pos)
  have hmin : IsMinOn (augmentedLagrangian f₁ (fun z => A₁ z - (b - A₂ (x₂ k)))
      (toDualMap ℝ F (y k)) ρ) univ (x₁ n) := by
    intro z hz
    have h : Augmented_Lagrangian_Function E₁ E₂ F admm ρ (x₁ (k+1), x₂ k, y k) ≤
        Augmented_Lagrangian_Function E₁ E₂ F admm ρ (z, x₂ k, y k) := admm.itex₁ k hz
    rw [hk] at h
    simp only [sourceLagrangian_eq] at h
    dsimp only [augmentedLagrangian]
    have heq : ∀ w, A₁ w - (b - A₂ (x₂ k)) = A₁ w + A₂ (x₂ k) - b := by intro w; abel
    simpa only [heq, toDualMap_apply_apply] using!
      (show f₁ (x₁ n) + inner ℝ (y k) (A₁ (x₁ n) + A₂ (x₂ k) - b) +
        ρ / 2 * ‖A₁ (x₁ n) + A₂ (x₂ k) - b‖ ^ 2 ≤
        f₁ z + inner ℝ (y k) (A₁ z + A₂ (x₂ k) - b) + ρ / 2 * ‖A₁ z + A₂ (x₂ k) - b‖ ^ 2 by linarith)
  have hd := (isMinOn_augmentedLagrangian_iff_subgradient admm.cf₁ A₁
    (b - A₂ (x₂ k)) (toDualMap ℝ F (y k)) admm.hrho.le (x₁ n)).mp hmin
  rw [SubderivAt_eq, mem_innerProductSubdifferentialAt_iff]
  convert! hd using 1
  ext z
  simp [k, toDualMap_apply_apply, ContinuousLinearMap.adjoint_inner_left]
  ring

include admm in private lemma ADMM_iter_process₂ : ∀ n : ℕ+ ,
      (- A₂† (y (n - 1))- ρ • (A₂† (A₁ (x₁ n) + A₂ (x₂ n) -b))) ∈ SubderivAt f₂ (x₂ n) := by
  intro n
  let k : ℕ := (n : ℕ) - 1
  have hk : k + 1 = (n : ℕ) := Nat.sub_add_cancel (show 1 ≤ (n : ℕ) from n.pos)
  have hmin : IsMinOn (augmentedLagrangian f₂ (fun z => A₂ z - (b - A₁ (x₁ n)))
      (toDualMap ℝ F (y k)) ρ) univ (x₂ n) := by
    intro z hz
    have h : Augmented_Lagrangian_Function E₁ E₂ F admm ρ (x₁ (k+1), x₂ (k+1), y k) ≤
        Augmented_Lagrangian_Function E₁ E₂ F admm ρ (x₁ (k+1), z, y k) := admm.itex₂ k hz
    rw [hk] at h
    simp only [sourceLagrangian_eq] at h
    dsimp only [augmentedLagrangian]
    have heq : ∀ w, A₂ w - (b - A₁ (x₁ n)) = A₁ (x₁ n) + A₂ w - b := by intro w; abel
    simpa only [heq, toDualMap_apply_apply] using!
      (show f₂ (x₂ n) + inner ℝ (y k) (A₁ (x₁ n) + A₂ (x₂ n) - b) +
        ρ / 2 * ‖A₁ (x₁ n) + A₂ (x₂ n) - b‖ ^ 2 ≤
        f₂ z + inner ℝ (y k) (A₁ (x₁ n) + A₂ z - b) + ρ / 2 * ‖A₁ (x₁ n) + A₂ z - b‖ ^ 2 by linarith)
  have hd := (isMinOn_augmentedLagrangian_iff_subgradient admm.cf₂ A₂
    (b - A₁ (x₁ n)) (toDualMap ℝ F (y k)) admm.hrho.le (x₂ n)).mp hmin
  rw [SubderivAt_eq, mem_innerProductSubdifferentialAt_iff]
  convert! hd using 1
  ext z
  simp [k, toDualMap_apply_apply, ContinuousLinearMap.adjoint_inner_left]
  ring

include admm admm_kkt in private lemma u_inthesubgradient : ∀ n : ℕ+ , u n ∈ SubderivAt f₁ (x₁ n) := by
  intro n
  let k : ℕ := (n : ℕ) - 1
  have hk : k + 1 = (n : ℕ) := Nat.sub_add_cancel (show 1 ≤ (n : ℕ) from n.pos)
  have hy := admm.itey k
  rw [hk] at hy
  have h := (ADMM_iter_process₁ (admm := admm)) n
  have heq : u n = - A₁† (y k) - ρ • A₁† (A₁ (x₁ n) + A₂ (x₂ k) - b) := by
    dsimp only [ADMM.Proof.u, ADMM.Proof.e₁, ADMM.Proof.e₂]
    rw [hy, ← admm_kkt.h.eq]
    simp only [map_sub, map_add, map_smul]
    dsimp only [k]
    module
  rw [heq]
  exact h

include admm admm_kkt in private lemma v_inthesubgradient : ∀ n : ℕ+ , v n ∈ SubderivAt f₂ (x₂ n) := by
  intro n
  let k : ℕ := (n : ℕ) - 1
  have hk : k + 1 = (n : ℕ) := Nat.sub_add_cancel (show 1 ≤ (n : ℕ) from n.pos)
  have hy := admm.itey k
  rw [hk] at hy
  have h := (ADMM_iter_process₂ (admm := admm)) n
  have heq : v n = - A₂† (y k) - ρ • A₂† (A₁ (x₁ n) + A₂ (x₂ n) - b) := by
    dsimp only [ADMM.Proof.v, ADMM.Proof.e₁, ADMM.Proof.e₂]
    rw [hy, ← admm_kkt.h.eq]
    simp only [map_sub, map_add, map_smul]
    dsimp only [k]
    module
  rw [heq]
  exact h

/- ADMMEnergy proof stage. -/

include admm in private lemma Φ_isdescending_eq1 : ∀ n , A₁ (x₁ (n + 1)) + A₂ (x₂ (n + 1)) - b
      = (1 / (τ * ρ)) • (y (n + 1) - y n):= by
   intro n
   rw [admm.itey n,add_comm (y n)]
   simp only [one_div, mul_inv_rev, add_sub_cancel_right]
   rw [smul_smul, mul_assoc]
   nth_rw 2 [← mul_assoc]
   have htau1 : τ⁻¹ * τ = 1:= by
      refine inv_mul_cancel₀ ?_
      linarith[admm.htau.1];
   have hrho1 : ρ⁻¹ * ρ = 1:= by
      refine inv_mul_cancel₀ ?_
      linarith[admm.hrho];
   rw [htau1 , one_mul, hrho1, one_smul]

include admm admm_kkt in private lemma Φ_isdescending_eq2 : ∀ n , (1 / (τ * ρ)) • (y (n + 1) - y n)
      = (1 / (τ * ρ)) • (ey (n + 1) - ey n):= by
   intro n
   calc
      _ = (1 / (τ * ρ)) • (y (n + 1) - y' + y' - y n) := by rw [sub_add, sub_self, sub_zero]
      _ = (1 / (τ * ρ)) • (y (n + 1) - y' - (y n - y')) := by simp only [one_div,
        mul_inv_rev, sub_add_cancel, sub_sub_sub_cancel_right]

include admm admm_kkt in private lemma Φ_isdescending_eq3  : ∀ n , A₁ (x₁ (n + 1)) + A₂ (x₂ (n + 1)) - b
      = A₁ (e₁ (n + 1)) + A₂ (e₂ (n + 1)) := by
   intro n
   calc
      _ = A₁ (x₁ (n + 1)) + A₂ (x₂ (n + 1)) - (A₁ x₁' + A₂ x₂') := by rw [Satisfaction_ofthekkt.eq]
      _ = A₁ (x₁ (n + 1)) - A₁ x₁' + (A₂ (x₂ (n + 1)) - A₂ x₂') :=
         add_sub_add_comm (A₁  (x₁ (n + 1))) (A₂ (x₂ (n + 1))) (A₁  x₁') (A₂ x₂')
      _ = A₁ ((x₁ (n + 1)) - x₁') + A₂ ((x₂ (n + 1)) - x₂') := by simp only [map_sub]
      _ = A₁ (e₁ (n + 1)) + A₂ (e₂ (n + 1)) := by rw [ADMM.Proof.e₁, ADMM.Proof.e₂]

include admm admm_kkt in private lemma Φ_isdescending_eq3'  : ∀ n : ℕ+ , A₁ (x₁ n) + A₂ (x₂ n) - b = A₁ (e₁ n) + A₂ (e₂ n) := by
   intro n
   have := (Φ_isdescending_eq3 (admm := admm) (admm_kkt := admm_kkt)) n.natPred
   have h: n = n.natPred + 1 := by simp only [PNat.natPred_add_one]
   rw[← h] at this
   exact this

include admm admm_kkt in private lemma subgradientAt_mono_u  : ∀ n : ℕ+,
      (0 : ℝ) ≤ (inner ℝ (u (n) + A₁† y') (x₁ (n) - x₁')) := by
   intro n
   calc
      _= inner ℝ (u (n) - (- A₁† y')) (x₁ (n) - x₁') := by simp
      _≥ (0 : ℝ) := by
         apply subgradientAt_mono
         apply (u_inthesubgradient (admm := admm) (admm_kkt := admm_kkt))
         exact admm_kkt.h.subgrad₁

include admm admm_kkt in private lemma subgradientAt_mono_v : ∀ n : ℕ+,
      (0 : ℝ) ≤ (inner ℝ (v (n) + A₂† y') (x₂ (n) - x₂')) := by
   intro n
   calc
      _= inner ℝ (v (n) - (- A₂† y')) (x₂ (n) - x₂') := by simp
      _≥ (0 : ℝ) := by
         apply subgradientAt_mono
         apply (v_inthesubgradient (admm := admm) (admm_kkt := admm_kkt))
         exact admm_kkt.h.subgrad₂

include admm admm_kkt in private lemma expended_u_gt_zero : ∀ n, (0 : ℝ) ≤
      (inner ℝ ( -ey (n + 1) - ((1-τ) * ρ) • (A₁ (e₁ (n + 1)) + A₂ (e₂ (n + 1)))
      - (ρ • (A₂ (x₂ (n) - x₂ (n+1))))) (A₁ (e₁ (n + 1)))):= by
   intro n
   let Ae1 := A₁ (e₁ (n + 1))
   let e' := e₁ (n + 1)
   let block := -ey (n + 1) - ((1-τ) * ρ) • (A₁ (e₁ (n + 1)) + A₂ (e₂ (n + 1)))
   - (ρ • (A₂ (x₂ (n) - x₂ (n+1))))
   let u' := - A₁† (y (n + 1) + ((1-τ) * ρ) • (A₁ (e₁ (n + 1)) + A₂ (e₂ (n + 1)))
         + (ρ • (A₂ (x₂ (n) - x₂ (n+1)))))
   let x_diff := x₁ (n + 1) - x₁'
   let succ_n := Nat.toPNat' (n + 1)
   calc
      _= inner ℝ block Ae1 := by rfl
      _= inner ℝ (A₁† block) (e') := by rw [ContinuousLinearMap.adjoint_inner_left]
      _= inner ℝ (u' + A₁† y') (x_diff) := by
         let block₁ := y (n + 1) + ((1-τ) * ρ) • (A₁ (e₁ (n + 1)) + A₂ (e₂ (n + 1))) + (ρ • (A₂ (x₂ (n) - x₂ (n+1))))
         have split_block : -block = block₁ - y' := by
            simp[block, block₁]
            have split_ey :  ey (n + 1) = (y (n + 1)) - y' := by rfl
            rw [split_ey]
            simp
            rw [sub_eq_add_neg,neg_sub (y' - y (n + 1)),add_comm,sub_eq_add_neg, neg_sub]
            rw [add_assoc,← smul_add,smul_sub]
            let A := ((1 - τ) * ρ) • ((A₁) (e₁ (n + 1)) + (A₂) (e₂ (n + 1)))
            let C := y (n + 1)
            let D := ρ • ((A₂) (x₂ n))
            let E := ρ • ((A₂) (x₂ (n + 1)))
            change A + (C - y' + (D - E)) = C + A + (D - E) - y'
            rw [← add_assoc,sub_eq_add_neg,← add_assoc,add_comm A C]
            rw [add_assoc,add_comm (-y') (D - E),← add_assoc,← sub_eq_add_neg]
         rw [← neg_neg block,split_block,neg_sub,A₁†.map_sub]
         have u'_eq : - A₁† block₁ = u' := by
            simp[u']
            rw [← A₁†.map_smul, ← A₁†.map_smul,smul_sub,← A₁†.map_smul, ← A₁†.map_smul]
            rw [← A₁†.map_sub,← A₁†.map_neg, ← A₁†.map_neg, ← A₁†.map_neg, ← A₁†.map_neg, ← A₁†.map_neg]
            rw [← A₁†.map_add, ← A₁†.map_add, ← A₁†.map_add]
            simp[block₁]
            rw [← smul_neg, neg_sub,smul_sub]
         have Aty'_eq : A₁† y' = A₁† y' := rfl
         rw [← u'_eq, Aty'_eq, add_comm, sub_eq_add_neg]
         simp[e', x_diff]
         rfl
      _= (inner ℝ (u (succ_n) + A₁† y') (x₁ (succ_n) - x₁')) := by rfl
      _≥ 0 := by apply (subgradientAt_mono_u (admm := admm) (admm_kkt := admm_kkt))

include admm admm_kkt in private lemma expended_v_gt_zero : ∀ n,
      (inner ℝ ( -ey (n + 1) - ((1 - τ) * ρ) • ((A₁ (e₁ (n + 1))) + (A₂ (e₂ (n + 1)))))
      (A₂ (e₂ (n + 1)))) ≥ (0 : ℝ) := by
   intro n
   let succ_n := Nat.toPNat' (n + 1)
   let ey' := ey (succ_n)
   let e₁' := e₁ (succ_n)
   let e₂' := e₂ (succ_n)
   let y_k_1 := y (succ_n)
   let v_k_1 := v (succ_n)
   let x_diff := x₂ (succ_n) - x₂'
   calc
   _ = inner ℝ ( -ey'- ((1 - τ) * ρ) • (A₁ e₁' + A₂ e₂')) (A₂ e₂') := by rfl
   _ = inner ℝ (A₂† (-ey'- ((1 - τ) * ρ) • (A₁ e₁' + A₂ e₂'))) (e₂') := by rw [ContinuousLinearMap.adjoint_inner_left]
   _ = inner ℝ (-A₂† (ey'+ ((1 - τ) * ρ) • (A₁ e₁' + A₂ e₂'))) (e₂') := by
      rw [sub_eq_add_neg,← neg_add,A₂†.map_neg]
   _ = inner ℝ (-A₂† (y_k_1 - y' + ((1 - τ) * ρ) • (A₁ e₁' + A₂ e₂'))) (e₂') := by
      have sub : ey' = y_k_1 - y' := by simp [ey', y_k_1] ;rfl
      rw [sub]
   _ = inner ℝ (-A₂† (y_k_1 + ((1 - τ) * ρ) • (A₁ e₁' + A₂ e₂')) + A₂† y') (e₂') := by
      rw [sub_eq_add_neg, add_comm y_k_1, add_assoc,A₂†.map_add]
      simp
   _ = inner ℝ (v_k_1 + A₂† y') x_diff := rfl
   _ ≥ (0 : ℝ) := by apply (subgradientAt_mono_v (admm := admm) (admm_kkt := admm_kkt))

private lemma starRingEnd_eq_R (x : ℝ) : (starRingEnd ℝ) x = x := rfl

include admm admm_kkt in private lemma expended_u_v_gt_zero : ∀ n , (inner ℝ (ey (n + 1)) (-(A₁ (e₁ (n + 1)) + A₂ (e₂ (n + 1)))))
      - (1 - τ) * ρ * ‖A₁ (e₁ (n+1)) + A₂ (e₂ (n+1))‖^2
      + ρ * (inner ℝ (-A₂ (x₂ (n) - x₂ (n + 1))) (A₁ (e₁ (n + 1)))) ≥ 0 := by
   intro n
   let A_e_sum := (A₁ (e₁ (n + 1))) + A₂ (e₂ (n + 1))
   let A_x_sum := -A₂ (x₂ (n) - x₂ (n + 1))
   let ey' := ey (n + 1)
   let Ae1 := A₁ (e₁ (n + 1))
   let Ae2 := A₂ (e₂ (n + 1))
   calc
   _ = inner ℝ ey' (-(A_e_sum)) - (1 - τ) * ρ * (inner ℝ A_e_sum A_e_sum)
      + ρ * (inner ℝ (A_x_sum) (Ae1)) := by rw [real_inner_self_eq_norm_sq]
   _ = inner ℝ ey' (-(A_e_sum)) + inner ℝ (- ((1 - τ) * ρ) • A_e_sum) A_e_sum
      + ρ * (inner ℝ A_x_sum Ae1) := by rw [smul_left,starRingEnd_eq_R];ring
   _ = inner ℝ (-ey') A_e_sum + inner ℝ (- ((1 - τ) * ρ) • A_e_sum) A_e_sum
      + ρ * (inner ℝ A_x_sum Ae1) := by
      rw [inner_neg_right (𝕜 := ℝ), inner_neg_left (𝕜 := ℝ), inner_neg_left (𝕜 := ℝ)]
   _ = inner ℝ (-ey' - ((1 - τ) * ρ) • A_e_sum) A_e_sum + ρ * (inner ℝ A_x_sum Ae1) := by
      rw [← add_left];ring_nf
      have sub: -ey' + (τ * ρ - ρ) • A_e_sum = -ey' - (-(τ * ρ) + ρ) • A_e_sum := by
         rw [← sub_eq_zero,sub_eq_add_neg]
         rw [sub_eq_add_neg (G := F) (-ey') ((-(τ * ρ) + ρ) • A_e_sum)]
         rw [← neg_one_smul (R := ℝ) (-ey' + -((-(τ * ρ) + ρ) • A_e_sum))]
         rw [smul_add (-1)  (-ey') (-((-(τ * ρ) + ρ) • A_e_sum))]
         rw [neg_smul_neg, neg_smul_neg,one_smul, one_smul]
         rw [add_assoc, add_comm, add_assoc,add_comm ey' ((-(τ * ρ) + ρ) • A_e_sum)]
         rw [add_assoc]
         rw [add_neg_cancel, add_zero]
         rw [← add_smul (τ * ρ - ρ) (-(τ * ρ) + ρ) (A_e_sum)]
         rw [add_comm (-(τ * ρ)) ρ, ← add_assoc]
         rw [sub_eq_add_neg, add_assoc (τ * ρ) (-ρ) ρ, add_comm (-ρ) ρ, add_neg_cancel, add_zero, add_neg_cancel, zero_smul]
      rw [sub]
   _ = inner ℝ (-ey' - ((1 - τ) * ρ) • A_e_sum) (Ae1 + Ae2) + ρ * (inner ℝ A_x_sum Ae1) := by rfl
   _ = inner ℝ (-ey' - ((1 - τ) * ρ) • A_e_sum) Ae1 + inner ℝ (-ey' - ((1 - τ) * ρ) • A_e_sum) Ae2
      + ρ * (inner ℝ A_x_sum Ae1) := by rw [inner_add_right]
   _ = inner ℝ (-ey' - ((1 - τ) * ρ) • A_e_sum) Ae2
      + inner ℝ (-ey' - ((1 - τ) * ρ) • A_e_sum + ρ • A_x_sum) Ae1 := by
      rw [inner_add_left,add_assoc]
      rw [inner_smul_left A_x_sum Ae1 ρ, starRingEnd_eq_R, add_comm];ring
   _ = (inner ℝ ( -ey (n + 1) - ((1 - τ) * ρ) • ((A₁ (e₁ (n + 1))) + (A₂ (e₂ (n + 1)))))
       (A₂ (e₂ (n + 1)))) +
       (inner ℝ ( -ey (n + 1) - ((1-τ) * ρ) • (A₁ (e₁ (n + 1)) + A₂ (e₂ (n + 1))) - (ρ • (A₂ (x₂ (n) - x₂ (n+1)))))
       (A₁ (e₁ (n + 1)))) := by
         have sub : ρ • (A₂ (x₂ (n + 1)) - A₂ (x₂ (n))) = -1 • ρ • (A₂ (x₂ (n)) - A₂ (x₂ (n + 1))) := by
            rw [smul_comm,neg_one_smul,neg_sub]
         simp[ey', A_e_sum, Ae2, A_x_sum, Ae1]
         nth_rw 5 [sub_eq_add_neg]
         rw [← neg_one_smul (R := ℝ) (ρ • (A₂ (x₂ n) - A₂ (x₂ (n + 1)))),sub]
         simp only [Int.reduceNeg, neg_smul, one_smul]
   _ ≥ 0 := by
      apply add_nonneg
      apply (expended_v_gt_zero (admm := admm) (admm_kkt := admm_kkt))
      apply (expended_u_gt_zero (admm := admm) (admm_kkt := admm_kkt))

include admm admm_kkt in private lemma substitution1 : ∀ n , - ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₂ (e₂ (n+1))) ) = ρ * (inner ℝ (A₂ (x₂ n - x₂ (n+1))) (A₂ (e₂ (n+1))) ) := by
   intro n
   rw [neg_mul (ρ) (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₂ (e₂ (n+1))))]
   rw [← mul_neg]
   rw [← inner_neg_left (A₂ (x₂ (n+1) - x₂ n)) (A₂ (e₂ (n+1)))]
   rw [← map_neg A₂ (x₂ (n+1) - x₂ n)]
   rw [neg_sub (x₂ (n+1)) (x₂ n)]

include admm admm_kkt in private lemma substitution2 : ∀ n , A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b - A₂ (e₂ (n+1)) = A₁ (e₁ (n+1)) := by
   intro n
   have h := (Φ_isdescending_eq3 (admm := admm) (admm_kkt := admm_kkt)) n
   simp [h]

include admm admm_kkt in private lemma Φ_isdescending_inequ1 : ∀ n , 1/(τ * ρ) * (inner ℝ (ey (n+1)) ((ey n)-(ey (n+1))))
      - (1-τ)*ρ*‖admm.A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b‖^2
      + ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b))
      -ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₂ (e₂ (n+1))) ) ≥ 0 := by
   intro n
   let pm1 := 1 / (τ * ρ)
   let pm2 := (1 - τ) * ρ
   have h1:  pm1 * (inner ℝ (ey (n+1)) ((ey n)-(ey (n+1))))
      = (inner ℝ (ey (n + 1)) (-((A₁ (e₁ (n + 1))) + A₂ (e₂ (n + 1))))) := by
      calc  pm1 * (inner ℝ (ey (n+1)) ((ey n)-(ey (n+1))))
         _ = (inner ℝ (ey (n+1)) ( pm1 • ((ey n)-(ey (n+1))) )) := by
            rw [← real_inner_smul_right (ey (n+1)) ((ey n)-(ey (n+1))) pm1]
         _ = (inner ℝ (ey (n+1)) ( pm1 • -((ey (n+1))-(ey n)) )) := by
            rw [← neg_sub (ey (n+1)) (ey n)]
         _ = (inner ℝ (ey (n+1)) ( -(pm1 • ((ey (n+1))-(ey n))) )) := by
            rw [smul_neg]
         _ = (inner ℝ (ey (n+1)) ( -(A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b) )) := by
            rw [← (Φ_isdescending_eq2 (admm := admm) (admm_kkt := admm_kkt)), ← (Φ_isdescending_eq1 (admm := admm))]
         _ = (inner ℝ (ey (n+1)) (-(A₁ (e₁ (n+1)) + A₂ (e₂ (n+1))))) := by
            rw [(Φ_isdescending_eq3 (admm := admm) (admm_kkt := admm_kkt))]
   have h2:  pm2*‖admm.A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b‖^2 = pm2*‖admm.A₁ (e₁ (n+1)) + A₂ (e₂ (n+1))‖^2 := by
      rw [(Φ_isdescending_eq3 (admm := admm) (admm_kkt := admm_kkt))]
   have h3: ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b)) -ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₂ (e₂ (n+1))) )
   =  ρ * (inner ℝ (-A₂ (x₂ (n) - x₂ (n + 1))) (A₁ (e₁ (n+1)))) := by
      calc ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b))
         -ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₂ (e₂ (n+1))) )
         _ = ρ * (inner ℝ (- (A₂ (x₂ (n) - x₂ (n+1)))) (A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b))
         - ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₂ (e₂ (n+1))) ) := by
            rw [← neg_sub (x₂ n) (x₂ (n+1))]
            rw [map_neg A₂ (x₂ (n) - x₂ (n+1))]
         _ = - ρ * (inner ℝ (A₂ (x₂ (n) - x₂ (n+1))) (A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b))
         - ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₂ (e₂ (n+1))) ) := by
            rw [inner_neg_left (A₂ (x₂ (n) - x₂ (n+1))) (A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b)]
            simp
         _ = - ρ * (inner ℝ (A₂ (x₂ (n) - x₂ (n+1))) (A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b))
         + ρ * (inner ℝ (A₂ (x₂ n - x₂ (n+1))) (A₂ (e₂ (n+1))) ) := by
            rw [← (substitution1 (admm := admm) (admm_kkt := admm_kkt))]
            simp only [map_sub, neg_mul];rfl
         _ = ρ * (inner ℝ (A₂ (x₂ n - x₂ (n+1))) (A₂ (e₂ (n+1))) )
         - ρ * (inner ℝ (A₂ (x₂ (n) - x₂ (n+1))) (A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b)) := by
            ring
         _ = ρ * (inner ℝ (A₂ (x₂ (n) - x₂ (n+1))) (A₂ (e₂ (n+1)) - (A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b))):= by
            rw [← mul_sub]
            rw [← inner_sub_right (A₂ (x₂ (n) - x₂ (n+1))) (A₂ (e₂ (n+1))) ((A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b))]
         _ = - ρ * (inner ℝ (A₂ (x₂ (n) - x₂ (n+1))) (A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b - A₂ (e₂ (n+1)))) := by
            rw [← neg_sub (A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b) (A₂ (e₂ (n+1)))]
            rw [inner_neg_right]
            simp only [map_sub, mul_neg, neg_mul]
         _ = - ρ * (inner ℝ (A₂ (x₂ (n) - x₂ (n+1))) (A₁ (e₁ (n+1)))) := by
            rw [(substitution2 (admm := admm) (admm_kkt := admm_kkt))]
         _ = ρ * (inner ℝ (-A₂ (x₂ (n) - x₂ (n + 1))) (A₁ (e₁ (n+1)))) := by
            rw [neg_mul (ρ) (inner ℝ (A₂ (x₂ (n) - x₂ (n + 1))) (A₁ (e₁ (n+1))))]
            rw [← mul_neg]
            rw [← inner_neg_left (A₂ (x₂ (n) - x₂ (n+1))) (A₁ (e₁ (n+1)))]
   rw [h1,h2]
   have h4: (inner ℝ (ey (n + 1)) (-((A₁ (e₁ (n + 1))) + A₂ (e₂ (n + 1)))))
   - pm2*‖admm.A₁ (e₁ (n+1)) + A₂ (e₂ (n+1))‖^2 +
   (ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b)) -ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₂ (e₂ (n+1))) )) = (inner ℝ (ey (n + 1)) (-((A₁ (e₁ (n + 1))) + A₂ (e₂ (n + 1)))))
   - pm2*‖admm.A₁ (e₁ (n+1)) + A₂ (e₂ (n+1))‖^2 +
   ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b)) -ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₂ (e₂ (n+1))) ) := by ring
   rw [← h4,h3]
   exact (expended_u_v_gt_zero (admm := admm) (admm_kkt := admm_kkt)) n

include admm admm_kkt in private lemma A'υ_inthesubgradient : ∀ n : ℕ+ , - (A₂†) (υ n) ∈ SubderivAt f₂ (x₂ n):= by
   intro n
   rw [ADMM.Proof.υ]
   have : v n = - A₂† (y n + (( 1 - τ) * ρ )•(A₁ (e₁ n) + A₂ (e₂ n))):= rfl
   rw[(Φ_isdescending_eq3' (admm := admm) (admm_kkt := admm_kkt)) , ← this]
   apply (v_inthesubgradient (admm := admm) (admm_kkt := admm_kkt))

include admm admm_kkt in private lemma Φ_isdescending_inequ2 :∀ n : ℕ+ ,
      inner ℝ ( - ( A₂† ( υ (n+1) - υ n ))) ((x₂ (n+1)) - (x₂ n)) ≥ ( 0 : ℝ ) := by
   intro n
   let A₂T := A₂†
   let A₂υn := - (A₂T ((υ) n))
   let A₂υn1 := - (A₂T ((υ) (n+1)))
   have h1 : A₂υn ∈ SubderivAt f₂ (x₂ n) := by apply (A'υ_inthesubgradient (admm := admm) (admm_kkt := admm_kkt))
   have h2 : A₂υn1 ∈ SubderivAt f₂ (x₂ (n+1)) := by apply (A'υ_inthesubgradient (admm := admm) (admm_kkt := admm_kkt)) (n+1)
   have mono : inner ℝ (A₂υn1 - A₂υn) (x₂ (n+1) - x₂ n) ≥ (0:ℝ):= subgradientAt_mono h2 h1
   have h: -(A₂T ((υ (n+1)) - (υ n))) = A₂υn1 - A₂υn := by
      calc
         -(A₂T ((υ (n+1)) - (υ n))) = - (A₂T (υ (n+1)) - A₂T (υ n)) := by continuity
         _=  (A₂T ((υ) n)) - (A₂T ((υ) (n+1))) := by simp
         _= - (A₂T ((υ) (n+1))) - (-(A₂T ((υ) n))) := by rw [sub_neg_eq_add,add_comm (- (A₂T ((υ) (n+1)))),sub_eq_add_neg]
         _= A₂υn1 - A₂υn := by rfl
   rwa [h]

include admm admm_kkt in private lemma Φ_isdescending_inequ3 : ∀ n : ℕ+ ,
      ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b)) ≤ M (n+1) := by
   intro n
   let A₂_x_diff := A₂ (x₂ (n+1) - x₂ n)
   let r_n := A₁ (x₁ n) + A₂ (x₂ n) - b
   let r_n_1 := A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b
   let υ_diff := υ (n+1) - υ n
   let y_diff := y (n+1) - y n
   let x_diff := x₂ (n+1) - x₂ n
   let A₂T := A₂†
   have h: ρ * (inner ℝ A₂_x_diff r_n_1) =
      M (n+1) + inner ℝ υ_diff A₂_x_diff := by
         calc
         ρ * (inner ℝ A₂_x_diff r_n_1) =
         (1 - τ) * ρ * (inner ℝ A₂_x_diff r_n_1) + (τ * ρ) * (inner ℝ A₂_x_diff r_n_1) := by
            linarith
         _= (1 - τ) * ρ * (inner ℝ A₂_x_diff r_n_1) + (inner ℝ A₂_x_diff ((τ * ρ) • r_n_1)) := by
            rw [inner_smul_right]
         _= (1 - τ) * ρ * (inner ℝ A₂_x_diff r_n_1) + (inner ℝ A₂_x_diff y_diff) := by
            have : (τ * ρ) • r_n_1 = y_diff := by
               simp [r_n_1, y_diff]
               rw [(Φ_isdescending_eq1 (admm := admm)), ← mul_smul, mul_div, mul_one, div_self, one_smul]
               intro H
               rw [mul_eq_zero] at H
               rcases H with _ | _
               · linarith [admm.htau]
               · linarith [admm.hrho]
            rw [this]
         _= (1 - τ) * ρ * (inner ℝ A₂_x_diff r_n) - (1 - τ) * ρ * (inner ℝ A₂_x_diff r_n)
          + (1 - τ) * ρ * (inner ℝ A₂_x_diff r_n_1) + (inner ℝ A₂_x_diff y_diff) := by
            rw [sub_self ((1 - τ) * ρ * (inner ℝ A₂_x_diff r_n)), zero_add]
         _= M (n+1) - (1 - τ) * ρ * (inner ℝ A₂_x_diff r_n)
          + (1 - τ) * ρ * (inner ℝ A₂_x_diff r_n_1) + (inner ℝ A₂_x_diff y_diff) := by
            rw [ADMM.Proof.M]; rfl
         _= (1 - τ) * ρ * ((inner ℝ A₂_x_diff r_n_1) - (inner ℝ A₂_x_diff r_n)) +
            M (n+1) + (inner ℝ A₂_x_diff y_diff) := by
            ring
         _= (1 - τ) * ρ * (inner ℝ A₂_x_diff (r_n_1 - r_n)) +
            M (n+1) + (inner ℝ A₂_x_diff y_diff) := by
            rw [← inner_sub_right]
         _= inner ℝ A₂_x_diff (((1 - τ) * ρ) • (r_n_1 - r_n)) +
            M (n+1) + (inner ℝ A₂_x_diff y_diff) := by
            rw [inner_smul_right]
         _= inner ℝ A₂_x_diff (υ_diff - y_diff) +
            M (n+1) + (inner ℝ A₂_x_diff y_diff) := by
            have : ((1 - τ) * ρ) • (r_n_1 - r_n) = υ_diff - y_diff := by
               rw [smul_sub]
               have h1: ((1 - τ) * ρ) • r_n_1 = υ (n+1) - y (n+1) := by
                  rw [ADMM.Proof.υ, add_sub_assoc, add_sub_left_comm, sub_self, add_zero]
               have h2: ((1 - τ) * ρ) • r_n = υ n - y n := by
                  rw [ADMM.Proof.υ, add_sub_assoc, add_sub_left_comm, sub_self, add_zero]
               rw [h1, h2, sub_sub_eq_add_sub, sub_add_comm, add_sub_assoc, sub_add_comm, sub_add]
            rw [this]
         _= M (n+1) + (inner ℝ A₂_x_diff υ_diff) := by
            rw [inner_sub_right]
            ring
         _= M (n+1) + (inner ℝ υ_diff A₂_x_diff) := by
            rw [real_inner_comm]
   have mono: (inner ℝ υ_diff A₂_x_diff) ≤ (0:ℝ) := by
      simp [υ_diff, A₂_x_diff]
      rw [← map_sub A₂]
      have : ((inner ℝ υ_diff  A₂_x_diff):ℝ) = ((inner ℝ (A₂T υ_diff) x_diff):ℝ) := by
         rw [ContinuousLinearMap.adjoint_inner_left]
      rw [this]
      apply neg_nonneg.1
      rw [← inner_neg_left]
      apply (Φ_isdescending_inequ2 (admm := admm) (admm_kkt := admm_kkt))
   linarith

include admm admm_kkt in private lemma Φ_isdescending_inequ4 : ∀ n : ℕ+, 1 / (τ * ρ) * (inner ℝ (ey (n + 1)) ((ey n) - (ey (n + 1))))
      - (1 - τ) * ρ * ‖A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b‖^2 + M (n + 1)
      - ρ * (inner ℝ (A₂ (x₂ (n + 1) - x₂ n)) (A₂ (e₂ (n+1))) ) ≥ 0:= by
   intro n
   let a := 1/(τ*ρ) * (inner ℝ (ey (n+1)) ((ey n)-(ey (n+1))))
      - (1-τ)*ρ*‖A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b‖^2
   let b0 := M (n+1)
   let c := ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₂ (e₂ (n+1))) )
   let d := ρ * (inner ℝ (A₂ (x₂ (n+1) - x₂ n)) (A₁ (x₁ (n+1)) + A₂ (x₂ (n+1)) - b))
   have dleqb: d ≤ b0 := by apply (Φ_isdescending_inequ3 (admm := admm) (admm_kkt := admm_kkt))
   have h : a + d - c ≥ 0 := by apply (Φ_isdescending_inequ1 (admm := admm) (admm_kkt := admm_kkt))
   have : a + b0 - c ≥ 0 := by linarith
   exact this
end Proof
end Hilbert
end ADMM

/-
Copyright (c) 2024 Zichen Wang, Yifan Bai, Pengfei Hao, Yuqing Gao, Anqing Shen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Zichen Wang, Yifan Bai, Pengfei Hao, Yuqing Gao, Anqing Shen
-/
import ReasLib.Analysis.Series.SummationByParts
import «experiment».«optlib-merge».tests.ADMMEnergyRecovery
import ReasLib.Optimization.Algorithms.ADMM.Descent
import «experiment».«optlib-merge».tests.ADMMBlockRecovery
import «experiment».«optlib-merge».tests.SubgradientPropertiesRecovery
import «experiment».«optlib-merge».tests.SubgradientComputationRecovery
import ReasLib.Analysis.Normed.Convex
import ReasLib.Analysis.Calculus.Gradient.Add
import ReasLib.Analysis.Convex.Subdifferential.Within.Basic
import ReasLib.Analysis.Convex.Subdifferential.Within.Real
import Mathlib.Tactic
noncomputable section
namespace OptlibRecovery.ADMMScheme.ADMM_Converge_Proof
open Set InnerProductSpace Topology Filter InnerProduct Bornology Metric Real
open OptlibRecovery.SubgradientView OptlibRecovery.SubgradientProperties OptlibRecovery.SubgradientComputation
open scoped Pointwise
variable {E₁ E₂ F : Type*}
[NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
[NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
[NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {admm : ADMM E₁ E₂ F} {admm_kkt : Existance_of_kkt admm}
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

lemma nonneg_prime [Setting E₁ E₂ F admm admm_kkt]: 1 + τ - τ ^ 2 > 0 := by
  have ht := admm.htau.1
  have hu := admm.htau.2
  have hs : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 := Real.sqrt_nonneg (5 : ℝ)
  have hs1 : 1 < Real.sqrt 5 := by nlinarith
  have hprod := mul_pos (show 0 < (1 + Real.sqrt 5) / 2 - τ by linarith)
    (show 0 < (1 + Real.sqrt 5) / 2 + τ - 1 by linarith)
  nlinarith

lemma nonneg₁ [Setting E₁ E₂ F admm admm_kkt]: min τ (1 + τ - τ ^ 2) > 0 := by
   rcases admm.htau with ⟨h1, _⟩
   have h2 : 1 + τ - τ ^ 2 > 0 := nonneg_prime
   apply lt_min h1 h2


lemma nonneg₂ [Setting E₁ E₂ F admm admm_kkt]: min 1 (1 + 1 / τ - τ) > 0 := by
  apply lt_min one_pos
  have heq : 1 + 1 / τ - τ = (1 + τ - τ ^ 2) / τ := by
    field_simp [admm.htau.1.ne']; ring
  rw [heq]
  exact div_pos nonneg_prime admm.htau.1

lemma Φ₁_nonneg [Setting E₁ E₂ F admm admm_kkt]:
∀ n : ℕ+ , 0 ≤ (min τ (1 + τ - τ ^ 2) ) * ρ * ‖A₂ (x₂ n - x₂ (n + 1))‖ ^ 2 := by
   intro n
   have ha: 0 < (min τ (1 + τ - τ ^ 2) ) * ρ := by
      apply mul_pos nonneg₁ ADMM.hrho
   have ha': 0 ≤ (min τ (1 + τ - τ ^ 2) ) * ρ := by apply le_of_lt ha
   have hb: 0 ≤ ‖A₂ (x₂ n - x₂ (n + 1))‖ ^ 2 := by apply sq_nonneg
   apply mul_nonneg ha' hb


lemma Φ₂_nonneg [Setting E₁ E₂ F admm admm_kkt]:
∀ n : ℕ+ ,  0 ≤ (min 1 (1 + 1 / τ - τ )) * ρ * ‖A₁ (e₁ (n + 1)) + A₂ (e₂ (n + 1))‖ ^ 2 := by
   intro n
   have ha: 0 < (min 1 (1 + 1 / τ - τ )) * ρ := by
      apply mul_pos nonneg₂ ADMM.hrho
   have ha': 0 ≤ (min 1 (1 + 1 / τ - τ )) * ρ := by apply le_of_lt ha
   have hb: 0 ≤ ‖A₁ (e₁ (n + 1)) + A₂ (e₂ (n + 1))‖ ^ 2 := by apply sq_nonneg
   apply mul_nonneg ha' hb


lemma big_is_ge_zero [Setting E₁ E₂ F admm admm_kkt]: ∀ n : ℕ+,
(min τ (1 + τ - τ ^ 2)) * ρ * ‖A₂ (x₂ n - x₂ (n + 1))‖ ^ 2
+ (min 1 (1 + 1 / τ - τ)) * ρ * ‖A₁ (e₁ (n + 1)) + A₂ (e₂ (n + 1))‖ ^ 2
≥ 0 := by
   intro n
   have h1 :=Φ₁_nonneg n
   have h2 :=Φ₂_nonneg n
   apply add_nonneg h1 h2


lemma Φ_is_monotone [Setting E₁ E₂ F admm admm_kkt]: ∀ n : ℕ+, Φ n ≥ Φ (n+1) := by
   intro n
   let c := (min τ (1 + τ - τ ^ 2)) * ρ * ‖A₂ (x₂ n - x₂ (n + 1))‖ ^ 2
          + (min 1 (1 + 1 / τ - τ)) * ρ * ‖A₁ (e₁ (n + 1)) + A₂ (e₂ (n + 1))‖ ^ 2
   have h : c ≥ 0 := by apply big_is_ge_zero
   have h' : (Φ n) - (Φ (n + 1)) ≥ 0 := by
      calc
         _ ≥ c := by apply Φ_isdescending
         _ ≥ 0 := by apply h
   linarith [h']


lemma nonneg₃ [Setting E₁ E₂ F admm admm_kkt]: max (1 - τ) (1 - 1 / τ) ≥ 0 := by
  rcases le_or_gt τ 1 with hs | hs
  · exact le_trans (sub_nonneg.mpr hs) (le_max_left _ _)
  · have hi : τ⁻¹ ≤ 1 := (inv_le_one₀ admm.htau.1).mpr hs.le
    exact le_trans (by simpa only [one_div] using sub_nonneg.mpr hi) (le_max_right _ _)

lemma Φ_is_nonneg [Setting E₁ E₂ F admm admm_kkt]: ∀ n : ℕ , Φ n ≥ 0 := by
   intro n
   rcases admm.htau with ⟨h1, _⟩
   simp [Φ]
   have h2 : Ψ n ≥ 0 := by
      simp [Ψ];apply add_nonneg;repeat apply mul_nonneg
      apply inv_nonneg_of_nonneg; apply le_of_lt admm.hrho
      apply inv_nonneg_of_nonneg; apply le_of_lt h1
      apply pow_two_nonneg;apply mul_nonneg; apply le_of_lt admm.hrho; apply pow_two_nonneg
   have h3 : ((max (1 - τ) (1 - 1/τ)) * ρ) * ‖A₁ ((e₁) n) + A₂ ((e₂) n)‖ ^2 ≥ 0 := by
      repeat apply mul_nonneg
      apply nonneg₃
      apply le_of_lt admm.hrho
      apply pow_two_nonneg
   rw [← one_div];apply add_nonneg h2 h3


lemma Φ_sub_nonneg [Setting E₁ E₂ F admm admm_kkt]: ∀ n : ℕ+ , 0 ≤ (Φ n) - (Φ (n + 1)) := by
   intro n
   have h := big_is_ge_zero n
   apply le_trans
   · apply h
   · apply Φ_isdescending


lemma Φ_Summable₁' [Setting E₁ E₂ F admm admm_kkt] :
      ∃ (c : ℝ) , ∀ (n : ℕ), ∑ i ∈ Finset.range n, ((Φ i.succ ) - (Φ (i.succ + 1))) ≤ c := by
  refine ⟨Φ 1, fun n => ?_⟩
  simp only [Nat.succ_eq_add_one]
  rw [Finset.sum_range_sub' (f := fun i => Φ (i+1))]
  exact sub_le_self _ (Φ_is_nonneg (n+1))

lemma Φ_isSummable [Setting E₁ E₂ F admm admm_kkt] : Summable (fun n : ℕ => (Φ (n+1) ) - (Φ (n+1 + 1))) := by
   rcases Φ_Summable₁'  with ⟨c , hn⟩
   apply summable_of_sum_range_le (c:=c)
   intro n
   have :n + 1 > 0 := by linarith
   apply Φ_sub_nonneg (n + 1).toPNat'
   exact hn


theorem summable_of_nonneg_of_le {β : Type*} {f : β → ℝ} {g : β → ℝ}
(hg : ∀ (n : β), 0 ≤ g n) (hgf : ∀ (n : β), g n ≤ f n) (hf : Summable f) :
Summable g:=by
  exact Summable.of_nonneg_of_le hg hgf hf

lemma Φ_inequ₁ [Setting E₁ E₂ F admm admm_kkt] (m : ℕ+):
      (min 1 (1 + 1 / τ - τ )) * ρ * ‖A₁ (e₁ (m+1)) + A₂ (e₂ (m+1))‖ ^ 2 ≤ Φ m - Φ (m + 1) := by
   calc (min 1 (1 + 1 / τ - τ )) * ρ * ‖A₁ (e₁ (m+1)) + A₂ (e₂ (m+1))‖ ^ 2
      _≤ (min τ (1 + τ - τ ^ 2) )* ρ * ‖A₂ ((x₂ m )- x₂ (m + 1))‖ ^ 2
       + (min 1 (1 + 1 / τ - τ )) * ρ * ‖A₁ (e₁ (m + 1)) + A₂ (e₂ (m + 1))‖ ^ 2:=by
         simp only [one_div, le_add_iff_nonneg_left]
         exact Φ₁_nonneg m
      _≤ Φ m - Φ (m + 1) := by apply Φ_isdescending


lemma Summable₁' [Setting E₁ E₂ F admm admm_kkt] :
      ∀ (n : ℕ), (fun n => (min 1 (1 + 1 / τ - τ )) * ρ * ‖A₁ (e₁ (n+2)) + A₂ (e₂ (n+2))‖^2)  n
      ≤ (fun n : ℕ => (Φ (n+1) ) - (Φ (n+1 + 1))) n :=by
   intro n
   simp only
   let m := (n+1).toPNat'
   show (min 1 (1 + 1 / τ - τ )) * ρ * ‖A₁ (e₁ (m+1)) + A₂ (e₂ (m+1))‖ ^ 2 ≤ Φ m - Φ (m + 1)
   apply Φ_inequ₁


lemma Summable₁ [Setting E₁ E₂ F admm admm_kkt] : Summable (fun n => ‖A₁ (e₁ n) + A₂ (e₂ n)‖^2) :=by
   let φn := fun n => ‖A₁ (e₁ n) + A₂ (e₂ n)‖ ^ 2
   let φnsucc := fun n => (φn (n+2))
   show Summable φn
   rw[← summable_nat_add_iff 2]
   show Summable (fun n => φnsucc n)
   have φn_ge_zero': ∀ n , (min 1 (1 + 1 / τ - τ )) * ρ * φnsucc n ≥ 0 :=by
      intro n
      apply Φ₂_nonneg (n+1).toPNat'
   have h : (min 1 (1 + 1 / τ - τ )) * ρ ≠ 0 := by
      linarith [mul_pos nonneg₂ admm.hrho]
   rw[← summable_mul_left_iff h]
   exact Real.summable_of_nonneg_of_le_sub
     (V := fun n => Φ (n+1)) (L := 0) (fun n => Φ_is_nonneg (n+1))
     φn_ge_zero' Summable₁' 


lemma  Φ_inequ₂ [Setting E₁ E₂ F admm admm_kkt] (m : ℕ+) :
      (min τ (1 + τ - τ ^ 2)) * ρ * ‖A₂ (x₂ (m + 1) - x₂ m)‖^2 ≤ Φ m - Φ (m + 1) := by
   calc (min τ (1 + τ - τ ^ 2)) * ρ * ‖A₂ (x₂ (m + 1) - x₂ m)‖^2
      _≤ (min τ (1 + τ - τ ^ 2) )* ρ * ‖A₂ ((x₂ m )- x₂ (m + 1))‖ ^ 2
       + (min 1 (1 + 1 / τ - τ )) * ρ * ‖A₁ (e₁ (m + 1)) + A₂ (e₂ (m + 1))‖ ^ 2:=by
         rw[norm_comm A₂ (x₂ (m + 1)) (x₂ m)]
         simp only [map_sub, le_add_iff_nonneg_right]
         exact Φ₂_nonneg m
      _≤ Φ m - Φ (m + 1) := by apply Φ_isdescending


lemma Summable₂' [Setting E₁ E₂ F admm admm_kkt] :
      ∀ (n : ℕ), (fun n =>(min τ (1 + τ - τ ^ 2)) * ρ * ‖A₂ (x₂ (n + 1+ 1) - x₂ (n+1))‖^2) n
      ≤ (fun n : ℕ => (Φ (n+1) ) - (Φ (n+1 + 1))) n :=by
   intro n
   simp only
   let m := (n+1).toPNat'
   show (min τ (1 + τ - τ ^ 2)) * ρ * ‖A₂ (x₂ (m + 1) - x₂ m)‖^2 ≤ Φ m - Φ (m + 1)
   apply Φ_inequ₂

-- variable [Setting E₁ E₂ F admm admm_kkt]

lemma Summable₂ [Setting E₁ E₂ F admm admm_kkt]: Summable (fun n => ‖A₂ (x₂ (n + 1) - x₂ n)‖^2) :=by
   let φn := fun n => ‖A₂ (x₂ (n + 1) - x₂ n)‖^2
   let φnsucc := fun n => (φn (n+1))
   show Summable φn
   rw[← summable_nat_add_iff 1]
   show Summable (fun n => φnsucc n)
   have φn_ge_zero : ∀ n ,(min τ (1 + τ - τ ^ 2) )* ρ * φnsucc n ≥ 0 :=by
      intro n
      simp only [φnsucc , φn]
      rw[norm_comm A₂ (x₂ (n + 1 + 1)) (x₂ (n + 1))]
      apply Φ₁_nonneg (n+1).toPNat'
   have h : (min τ (1 + τ - τ ^ 2)) * ρ ≠ 0 := by
      linarith [mul_pos nonneg₁ admm.hrho]
   rw[← summable_mul_left_iff h]
   exact Real.summable_of_nonneg_of_le_sub
     (V := fun n => Φ (n+1)) (L := 0) (fun n => Φ_is_nonneg (n+1))
     φn_ge_zero Summable₂' 


lemma square_converge_zero₁ [Setting E₁ E₂ F admm admm_kkt]  (h : Tendsto (fun n => ‖A₁ (e₁ n) + A₂ (e₂ n)‖ ^ 2)  atTop (𝓝 0)) :
   Tendsto (fun n => ‖A₁ (e₁ n) + A₂ (e₂ n)‖)  atTop (𝓝 0) := by
   have : Tendsto (fun n => √((‖A₁ (e₁ n) + A₂ (e₂ n)‖)^2))  atTop (𝓝 √0) := by apply Filter.Tendsto.sqrt h
   rw [Real.sqrt_zero] at this; simp at this; exact this

-- ‖A₁ (e₁ n) + A₂ (e₂ n)‖ → 0

lemma converge_zero₁ [Setting E₁ E₂ F admm admm_kkt] : Tendsto (fun n => ‖A₁ (e₁ n) + A₂ (e₂ n)‖)  atTop (𝓝 0) := by
   have : Tendsto (fun n => ‖A₁ (e₁ n) + A₂ (e₂ n)‖ ^ 2)  atTop (𝓝 0) := by apply Summable.tendsto_atTop_zero Summable₁
   apply square_converge_zero₁ this

-- ‖A₁ (x₁ n) + A₂ (x₂ n) - b‖ → 0

lemma converge_zero₂ [Setting E₁ E₂ F admm admm_kkt] : Tendsto (fun n => ‖A₁ (x₁ n) + A₂ (x₂ n) - b‖)  atTop (𝓝 0) := by
   have eq : (fun n => ‖A₁ (e₁ n) + A₂ (e₂ n)‖) = (fun n => ‖A₁ (x₁ n) + A₂ (x₂ n) - b‖) := by
      funext n
      have : A₁ (e₁ n) + A₂ (e₂ n) = A₁ (x₁ n) + A₂ (x₂ n) - b := by
         rw [e₁, e₂]; simp
         calc
            _ = A₁ (x₁ n) + A₂ (x₂ n) - ((A₁ x₁') + (A₂ x₂')) := by rw [sub_add_sub_comm]
            _ = A₁ (x₁ n) + A₂ (x₂ n) - b + b - ((A₁ x₁') + (A₂ x₂')) := by rw [sub_add_cancel]
            _ = A₁ (x₁ n) + A₂ (x₂ n) - b := by rw [Satisfaction_ofthekkt.eq]; simp
      rw [this]
   rw [← eq]
   exact converge_zero₁

-- with the square norm of A₂ (x₂ (n + 1) - x₂ n) → 0, we can infer that the norm of A₂ (x₂ (n + 1) - x₂ n) also → 0

lemma square_converge_zero₃ [Setting E₁ E₂ F admm admm_kkt] (h : Tendsto (fun n => ‖A₂ (x₂ (n + 1) - x₂ n)‖ ^ 2)  atTop (𝓝 0)) :
   Tendsto (fun n => ‖A₂ (x₂ (n + 1) - x₂ n)‖)  atTop (𝓝 0) := by
   have : Tendsto (fun n => √((‖A₂ (x₂ (n + 1) - x₂ n)‖)^2))  atTop (𝓝 √0) := by apply Filter.Tendsto.sqrt h
   rw [Real.sqrt_zero] at this; simp [Real.sqrt_sq] at this; simp; exact this

-- the norm of A₂ (x₂ (n + 1) - x₂ n) → 0

lemma converge_zero₃ [Setting E₁ E₂ F admm admm_kkt]  : Tendsto (fun n => ‖A₂ (x₂ (n + 1) - x₂ n)‖)  atTop (𝓝 0) := by
   have : Tendsto (fun n => ‖A₂ (x₂ (n + 1) - x₂ n)‖ ^ 2)  atTop (𝓝 0) := by
      apply Summable.tendsto_atTop_zero Summable₂
   apply square_converge_zero₃ this

-- A₁ (e₁ n) + A₂ (e₂ n) → 0 (Note that this lemma is without the norm)

lemma Seq_converge_zero₁ [Setting E₁ E₂ F admm admm_kkt] : Tendsto (fun n => A₁ (e₁ n) + A₂ (e₂ n))  atTop (𝓝 0) := by
   apply tendsto_zero_iff_norm_tendsto_zero.2 converge_zero₁

-- A₁ (x₁ n) + A₂ (x₂ n) - b → 0

lemma Seq_converge_zero₂ [Setting E₁ E₂ F admm admm_kkt] : Tendsto (fun n => A₁ (x₁ n) + A₂ (x₂ n) - b)  atTop (𝓝 0) := by
   apply tendsto_zero_iff_norm_tendsto_zero.2 converge_zero₂

-- A₂ (x₂ (n + 1) - x₂ n) → 0

lemma Seq_converge_zero₃ [Setting E₁ E₂ F admm admm_kkt] : Tendsto (fun n => A₂ (x₂ (n + 1) - x₂ n))  atTop (𝓝 0) := by
   apply tendsto_zero_iff_norm_tendsto_zero.2 converge_zero₃

-- A₁ (e₁ (φ₁ n)) + A₂ (e₂ (φ₁ n)) → 0

end OptlibRecovery.ADMMScheme.ADMM_Converge_Proof

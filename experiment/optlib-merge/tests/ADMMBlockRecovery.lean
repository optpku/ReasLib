/-
Copyright (c) 2024 Zichen Wang, Yifan Bai, Pengfei Hao, Yuqing Gao, Anqing Shen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Zichen Wang, Yifan Bai, Pengfei Hao, Yuqing Gao, Anqing Shen
-/
import ReasLib.Optimization.Duality.AugmentedLagrangian
import «experiment».«optlib-merge».tests.ADMMFoundationRecovery
import «experiment».«optlib-merge».tests.SubgradientPropertiesRecovery
import «experiment».«optlib-merge».tests.SubgradientComputationRecovery
import ReasLib.Analysis.Normed.Convex
import ReasLib.Analysis.Calculus.Gradient.Add
import ReasLib.Analysis.Convex.Subdifferential.Within.Basic
import ReasLib.Analysis.Convex.Subdifferential.Within.Real
import Mathlib.Tactic
noncomputable section
namespace OptlibRecovery.ADMMScheme.ADMM_Converge_Proof
open Set InnerProductSpace Topology Filter InnerProduct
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

lemma ADMM_iter_process₁ [Setting E₁ E₂ F admm admm_kkt]: ∀ n : ℕ+ ,
      ( - A₁† (y (n - 1)) - ρ • (A₁† (A₁ (x₁ n) + A₂ (x₂ (n - 1)) - b))) ∈ SubderivAt f₁ (x₁ n) := by
  intro n
  let k : ℕ := (n : ℕ) - 1
  have hk : k + 1 = (n : ℕ) := Nat.sub_add_cancel (show 1 ≤ (n : ℕ) from n.pos)
  have hmin : IsMinOn (augmentedLagrangian f₁ (fun z => A₁ z - (b - A₂ (x₂ k)))
      (toDualMap ℝ F (y k)) ρ) univ (x₁ n) := by
    intro z hz
    have h : Augmented_Lagrangian_Function E₁ E₂ F admm.toOptProblem ρ (x₁ (k+1), x₂ k, y k) ≤
        Augmented_Lagrangian_Function E₁ E₂ F admm.toOptProblem ρ (z, x₂ k, y k) := admm.itex₁ k hz
    rw [hk] at h
    simp only [sourceLagrangian_eq] at h
    dsimp only [augmentedLagrangian]
    have heq : ∀ u, A₁ u - (b - A₂ (x₂ k)) = A₁ u + A₂ (x₂ k) - b := by intro u; abel
    simpa only [heq, toDualMap_apply_apply] using
      (show f₁ (x₁ n) + inner ℝ (y k) (A₁ (x₁ n) + A₂ (x₂ k) - b) +
        ρ / 2 * ‖A₁ (x₁ n) + A₂ (x₂ k) - b‖ ^ 2 ≤
        f₁ z + inner ℝ (y k) (A₁ z + A₂ (x₂ k) - b) + ρ / 2 * ‖A₁ z + A₂ (x₂ k) - b‖ ^ 2 by linarith)
  have hd := (isMinOn_augmentedLagrangian_iff_subgradient admm.cf₁ A₁
    (b - A₂ (x₂ k)) (toDualMap ℝ F (y k)) admm.hrho.le (x₁ n)).mp hmin
  rw [OptlibRecovery.SubgradientView.SubderivAt_eq, mem_innerProductSubdifferentialAt_iff]
  convert hd using 1
  ext z
  simp [k, toDualMap_apply_apply, ContinuousLinearMap.adjoint_inner_left]
  ring

lemma ADMM_iter_process₂ [Setting E₁ E₂ F admm admm_kkt]: ∀ n : ℕ+ ,
      (- A₂† (y (n - 1))- ρ • (A₂† (A₁ (x₁ n) + A₂ (x₂ n) -b))) ∈ SubderivAt f₂ (x₂ n) := by
  intro n
  let k : ℕ := (n : ℕ) - 1
  have hk : k + 1 = (n : ℕ) := Nat.sub_add_cancel (show 1 ≤ (n : ℕ) from n.pos)
  have hmin : IsMinOn (augmentedLagrangian f₂ (fun z => A₂ z - (b - A₁ (x₁ n)))
      (toDualMap ℝ F (y k)) ρ) univ (x₂ n) := by
    intro z hz
    have h : Augmented_Lagrangian_Function E₁ E₂ F admm.toOptProblem ρ (x₁ (k+1), x₂ (k+1), y k) ≤
        Augmented_Lagrangian_Function E₁ E₂ F admm.toOptProblem ρ (x₁ (k+1), z, y k) := admm.itex₂ k hz
    rw [hk] at h
    simp only [sourceLagrangian_eq] at h
    dsimp only [augmentedLagrangian]
    have heq : ∀ u, A₂ u - (b - A₁ (x₁ n)) = A₁ (x₁ n) + A₂ u - b := by intro u; abel
    simpa only [heq, toDualMap_apply_apply] using
      (show f₂ (x₂ n) + inner ℝ (y k) (A₁ (x₁ n) + A₂ (x₂ n) - b) +
        ρ / 2 * ‖A₁ (x₁ n) + A₂ (x₂ n) - b‖ ^ 2 ≤
        f₂ z + inner ℝ (y k) (A₁ (x₁ n) + A₂ z - b) + ρ / 2 * ‖A₁ (x₁ n) + A₂ z - b‖ ^ 2 by linarith)
  have hd := (isMinOn_augmentedLagrangian_iff_subgradient admm.cf₂ A₂
    (b - A₁ (x₁ n)) (toDualMap ℝ F (y k)) admm.hrho.le (x₂ n)).mp hmin
  rw [OptlibRecovery.SubgradientView.SubderivAt_eq, mem_innerProductSubdifferentialAt_iff]
  convert hd using 1
  ext z
  simp [k, toDualMap_apply_apply, ContinuousLinearMap.adjoint_inner_left]
  ring

lemma u_inthesubgradient [Setting E₁ E₂ F admm admm_kkt]: ∀ n : ℕ+ , u n ∈ SubderivAt f₁ (x₁ n) := by
  intro n
  let k : ℕ := (n : ℕ) - 1
  have hk : k + 1 = (n : ℕ) := Nat.sub_add_cancel (show 1 ≤ (n : ℕ) from n.pos)
  have hy := admm.itey k
  rw [hk] at hy
  have h := ADMM_iter_process₁ n
  have heq : u n = - A₁† (y k) - ρ • A₁† (A₁ (x₁ n) + A₂ (x₂ k) - b) := by
    dsimp only [u, e₁, e₂]
    rw [hy, ← admm_kkt.h.eq]
    simp only [map_sub, map_add, map_smul]
    dsimp only [k]
    module
  rw [heq]
  exact h

lemma v_inthesubgradient [Setting E₁ E₂ F admm admm_kkt]: ∀ n : ℕ+ , v n ∈ SubderivAt f₂ (x₂ n) := by
  intro n
  let k : ℕ := (n : ℕ) - 1
  have hk : k + 1 = (n : ℕ) := Nat.sub_add_cancel (show 1 ≤ (n : ℕ) from n.pos)
  have hy := admm.itey k
  rw [hk] at hy
  have h := ADMM_iter_process₂ n
  have heq : v n = - A₂† (y k) - ρ • A₂† (A₁ (x₁ n) + A₂ (x₂ n) - b) := by
    dsimp only [v, e₁, e₂]
    rw [hy, ← admm_kkt.h.eq]
    simp only [map_sub, map_add, map_smul]
    dsimp only [k]
    module
  rw [heq]
  exact h

lemma ADMM_iter_process₁' [Setting E₁ E₂ F admm admm_kkt]: ∀ n : ℕ+ ,0 ∈
      SubderivAt f₁ (x₁ n) + { A₁† (y n.natPred)} + {ρ • (A₁† (A₁ (x₁ n) + A₂ (x₂ n.natPred) - b))}:= by
  intro n
  let S := SubderivAt f₁ (x₁ n)
  let p := A₁† (y n.natPred)
  let q := ρ • A₁† (A₁ (x₁ n) + A₂ (x₂ n.natPred) - b)
  have h := ADMM_iter_process₁ n
  change -p - q ∈ S at h
  have hh : (-p-q+p)+q ∈ S + {p} + {q} := Set.add_mem_add (Set.add_mem_add h rfl) rfl
  convert hh using 1
  abel

lemma set_add_assoc {E : Type*}[NormedAddCommGroup E]
(p q r : Set E): p + q + r = p + (q + r) := by exact add_assoc p q r

lemma zero_in_add {E : Type*}[NormedAddCommGroup E]{a : E}{s : Set E}
   (h : 0 ∈ s + {a}) : -a ∈ s:= by
  simpa only [Set.add_singleton, Set.image_add_right, Set.mem_preimage, zero_add] using h

lemma change_item {α : Type*}[NormedAddCommGroup α]{S : Set α}{p q : α}(h : 0 ∈ S + {p} + {q}):
      - p - q ∈ S := by
  have hq := zero_in_add h
  have hp : -q + -p ∈ S := by
    simpa only [Set.add_singleton, Set.image_add_right, Set.mem_preimage] using hq
  convert hp using 1
  abel

lemma ADMM_iter_process₂'_eq3_1' [Setting E₁ E₂ F admm admm_kkt] : ∀ n : ℕ+ ,
      HasGradientAt (fun _ => f₁ (x₁ n)) 0 (x₂ n) := by
   intro n
   apply hasGradientAt_const

lemma ADMM_iter_process₂'_eq3_1 [Setting E₁ E₂ F admm admm_kkt]: ∀ n : ℕ+ ,
      SubderivAt (fun _ => f₁ (x₁ n)) (x₂ n) = 0 := by
   intro n
   apply SubderivAt_eq_gradient (convexOn_const (f₁ (x₁ n)) (convex_univ))
   apply ADMM_iter_process₂'_eq3_1'

lemma ADMM_iter_process₂'_eq3_2' [Setting E₁ E₂ F admm admm_kkt]: ∀ n : ℕ+ , ∀ x ,
      HasGradientAt (fun x => ⟪y n.natPred , (A₁ (x₁ n)) + (A₂ x) - b⟫) (A₂† (y n.natPred)) x := by
  intro n x
  have h := (inner_gradient admm.A₂ (admm.y n.natPred) x).add_const
    (inner ℝ (admm.y n.natPred) (admm.A₁ (admm.x₁ n) - admm.b))
  convert h using 1
  funext z
  simp only [inner_add_right, inner_sub_right]
  ring

lemma inner_continuous2 [Setting E₁ E₂ F admm admm_kkt]:∀ n : ℕ+ ,
      ContinuousOn (fun x => ⟪y n.natPred , (A₁ (x₁ n)) + (A₂ x) - b⟫) univ:= by
  intro n
  exact (continuous_const.inner ((continuous_const.add admm.A₂.continuous).sub continuous_const)).continuousOn

lemma ADMM_iter_process₂'_eq3_2 [Setting E₁ E₂ F admm admm_kkt]: ∀ n : ℕ+ ,
      SubderivAt (fun x => ⟪y n.natPred , (A₁ (x₁ n)) + (A₂ x) - b⟫) (x₂ n) = { A₂† (y n.natPred)} := by
   intro n
   apply SubderivAt_eq_gradient (inner_convex2 n)
   apply ADMM_iter_process₂'_eq3_2'

lemma ADMM_iter_process₂'_eq3_3' [Setting E₁ E₂ F admm admm_kkt]: ∀ n : ℕ+ ,
      HasGradientAt (fun x => ρ / 2 * ‖(A₁ (x₁ n)) + (A₂ x) - b‖ ^ 2)
      (ρ • (A₂† (A₁ (x₁ n) + A₂ (x₂ n) - b))) (x₂ n) := by
  intro n
  have hc : (2 : ℝ) * (admm.ρ / 2) = admm.ρ := by ring
  have harg : ∀ z, admm.A₂ z - (admm.b - admm.A₁ (admm.x₁ n)) =
      admm.A₁ (admm.x₁ n) + admm.A₂ z - admm.b := by intro z; abel
  simpa only [hc, harg] using admm.A₂.hasGradientAt_const_mul_norm_sub_sq
    (admm.ρ / 2) (admm.b - admm.A₁ (admm.x₁ n)) (admm.x₂ n)

lemma ADMM_iter_process₂'_eq3_3 [Setting E₁ E₂ F admm admm_kkt]: ∀ n : ℕ+ ,
      SubderivAt (fun x => ρ / 2 * ‖(A₁ (x₁ n)) + (A₂ x) - b‖ ^ 2) (x₂ n) = {ρ • (A₂† (A₁ (x₁ n) + A₂ (x₂ n) - b))} := by
   intro n
   apply SubderivAt_eq_gradient (norm_covex2 n)
   apply ADMM_iter_process₂'_eq3_3'

lemma ADMM_iter_process₂'_eq2_1 [Setting E₁ E₂ F admm admm_kkt]: ∀ n : ℕ+ ,
      SubderivAt (fun x ↦ (Augmented_Lagrangian_Function E₁ E₂ F admm.toOptProblem ρ) (x₁ n , x , y n.natPred)) (x₂ n) =
      SubderivAt (fun _ => f₁ (x₁ n)) (x₂ n) + SubderivAt f₂ (x₂ n) +
      SubderivAt (fun x => ⟪y n.natPred , (A₁ (x₁ n)) + (A₂ x) - b⟫) (x₂ n) +
      SubderivAt (fun x => ρ / 2 * ‖(A₁ (x₁ n)) + (A₂ x) - b‖ ^ 2) (x₂ n):= by
   intro n
   have hfun : (fun z ↦ (Augmented_Lagrangian_Function E₁ E₂ F admm.toOptProblem ρ) (x₁ n, z, y n.natPred)) =
       (fun _ => f₁ (x₁ n)) + f₂ + (fun z => ⟪y n.natPred, A₁ (x₁ n) + A₂ z - b⟫) +
       (fun z => ρ / 2 * ‖A₁ (x₁ n) + A₂ z - b‖ ^ 2) := by
     funext z
     exact sourceLagrangian_eq E₁ E₂ F admm.toOptProblem ρ (x₁ n) z (y n.natPred)
   rw [hfun]
   rw[SubderivAt.add (convexOn_const (f₁ (x₁ n)) (convex_univ)) admm.cf₂
   (@continuousOn_const E₂ ℝ _ _ univ (f₁ (x₁ n))) (x₂ n)]
   rw[SubderivAt.add (ConvexOn.add (convexOn_const (f₁ (x₁ n)) (convex_univ)) admm.cf₂)
   (inner_convex2 n) (ContinuousOn.add (@continuousOn_const E₂ ℝ _ _ univ (f₁ (x₁ n)))  f₂_continuous) (x₂ n)]
   rw[SubderivAt.add (ConvexOn.add (ConvexOn.add (convexOn_const (f₁ (x₁ n)) (convex_univ)) admm.cf₂) (inner_convex2 n))
   (norm_covex2 n) (ContinuousOn.add (ContinuousOn.add (@continuousOn_const E₂ ℝ _ _ univ (f₁ (x₁ n)))  f₂_continuous) (inner_continuous2 n)) (x₂ n)]

-- #check

lemma ADMM_iter_process₂'_eq1 [Setting E₁ E₂ F admm admm_kkt]: ∀ n : ℕ+ ,
      SubderivAt f₂ (x₂ n) + { A₂† (y n.natPred)} + {ρ • (A₂† (A₁ (x₁ n) + A₂ (x₂ n) - b))}
      = SubderivAt (fun x ↦ (Augmented_Lagrangian_Function E₁ E₂ F admm.toOptProblem ρ) (x₁ n , x , y n.natPred)) (x₂ n):= by
   intro n
   rw [ADMM_iter_process₂'_eq2_1 n, ADMM_iter_process₂'_eq3_1 n,
     ADMM_iter_process₂'_eq3_2 n, ADMM_iter_process₂'_eq3_3 n, zero_add]

lemma ADMM_iter_process₂' [Setting E₁ E₂ F admm admm_kkt]: ∀ n : ℕ+ , 0 ∈
      SubderivAt f₂ (x₂ n) + { A₂† (y (n - 1))} + {ρ • (A₂† (A₁ (x₁ n) + A₂ (x₂ n) - b))}:= by
  intro n
  let S := SubderivAt f₂ (x₂ n)
  let p := A₂† (y ((n : ℕ)-1))
  let q := ρ • A₂† (A₁ (x₁ n) + A₂ (x₂ n) - b)
  have h := ADMM_iter_process₂ n
  change -p - q ∈ S at h
  have hh : (-p-q+p)+q ∈ S + {p} + {q} := Set.add_mem_add (Set.add_mem_add h rfl) rfl
  convert hh using 1
  abel
end OptlibRecovery.ADMMScheme.ADMM_Converge_Proof

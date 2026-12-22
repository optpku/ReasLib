/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import ReasLib.Analysis.Convex.Subdifferential.Within.InnerProduct
public import ReasLib.Analysis.Convex.Subdifferential.Within.Real

/-!
# Finite-prefix bounds for subgradient descent

A subgradient step bounds the comparison gap by the drop in squared distance
to a reference point plus a squared step error. Summing the inequality
telescopes the distance terms and gives a weighted bound for any common
lower bound on the objective values in the prefix.

With bounded selected subgradients, the module bounds the smallest objective
value in the prefix and specializes the estimate to constant positive stepsizes
and to normalized updates of a fixed positive length.
-/

@[expose] public section

section
noncomputable section
open Set InnerProductSpace
open scoped BigOperators
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- A subgradient step controls the squared-distance potential to any comparison point.
The exact norm error is retained, and a zero step is permitted. -/
theorem subgradient_step_potential {f:E→ℝ} {x g:E} {a:ℝ}
    (hg:g∈innerProductSubdifferentialAt f x) (ha:0≤a) (z:E) :
    2*a*(f x-f z) ≤ ‖x-z‖^2-‖x-a • g-z‖^2+a^2*‖g‖^2 := by
  rw [mem_innerProductSubdifferentialAt_iff,←subdifferentialWithinAt_univ] at hg
  have hs := hg z (mem_univ z)
  simp only [toDualMap_apply_apply] at hs
  have hn : inner ℝ g (z-x) = -inner ℝ g (x-z) := by rw [←neg_sub x z,inner_neg_right]
  rw [hn] at hs
  have hb : f x-f z ≤ inner ℝ g (x-z) := by linarith
  have hm := mul_le_mul_of_nonneg_left hb (show 0≤2*a by positivity)
  have he : ‖x-a • g-z‖^2 = ‖x-z‖^2-2*a*inner ℝ g (x-z)+a^2*‖g‖^2 := by
    rw [sub_right_comm,norm_sub_sq_real,inner_smul_right,
      real_inner_comm (x-z) g,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    ring
  rw [he]
  linarith

/- A finite weighted lower estimate along an explicit subgradient trajectory.
The comparison point is arbitrary; only selected supports are used. The sum may be empty,
and the exact squared update norm is kept for variable or normalized step policies. -/
theorem subgradient_weighted_lower_bound {f:E→ℝ} {x g:ℕ→E} {a:ℕ→ℝ}
    (n:ℕ) (ha:∀i<n,0≤a i) (hg:∀i<n,g i∈innerProductSubdifferentialAt f (x i))
    (hupdate:∀i<n,x (i+1)=x i-a i • g i) (z:E) (b:ℝ)
    (hb:∀i<n,b≤f (x i)) :
    2*(∑ i∈Finset.range n,a i)*(b-f z) ≤
      ‖x 0-z‖^2-‖x n-z‖^2+∑ i∈Finset.range n,(a i)^2*‖g i‖^2 := by
  calc
    _ = ∑ i∈Finset.range n,2*a i*(b-f z) := by rw [Finset.mul_sum,Finset.sum_mul]
    _ ≤ ∑ i∈Finset.range n,(‖x i-z‖^2-‖x (i+1)-z‖^2+(a i)^2*‖g i‖^2) := by
      apply Finset.sum_le_sum
      intro i hi
      have hin := Finset.mem_range.mp hi
      have hs := subgradient_step_potential (hg i hin) (ha i hin) z
      rw [←hupdate i hin] at hs
      exact (mul_le_mul_of_nonneg_left (sub_le_sub_right (hb i (Finset.mem_range.mp hi)) (f z))
        (mul_nonneg (show (0:ℝ)≤2 by norm_num) (ha i hin))).trans hs
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_range_sub']


open scoped NNReal

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private lemma subgradient_prefix_best_le {f : E → ℝ} (x : ℕ → E) {n i : ℕ} (hi : i<n) :
    sInf {v | ∃ j∈Finset.range n,f (x j)=v} ≤ f (x i) := by
  have hfin : {v | ∃ j∈Finset.range n,f (x j)=v}.Finite :=
    (Finset.finite_toSet (Finset.range n)).image (fun j => f (x j))
  exact csInf_le hfin.bddBelow ⟨i,Finset.mem_range.mpr hi,rfl⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private lemma subgradient_prefix_best_ge {f : E → ℝ} (x : ℕ → E) (z : E)
    {n : ℕ} (hn : 0<n) (hmin : ∀ i<n,f z≤f (x i)) :
    f z ≤ sInf {v | ∃ j∈Finset.range n,f (x j)=v} := by
  apply le_csInf
  · exact ⟨f (x 0),0,Finset.mem_range.mpr hn,rfl⟩
  · rintro v ⟨i,hi,rfl⟩
    exact hmin i (Finset.mem_range.mp hi)

private lemma subgradient_prefix_precise_bound {f : E → ℝ} {x g : ℕ → E} {a : ℕ → ℝ}
    (n : ℕ) (ha : ∀ i<n,0≤a i) (hg : ∀ i<n,g i∈innerProductSubdifferentialAt f (x i))
    (hupdate : ∀ i<n,x (i+1)=x i-a i • g i) (z : E) :
    2*(∑ i∈Finset.range n,a i)*(sInf {v | ∃ i∈Finset.range n,f (x i)=v}-f z) ≤
      ‖x 0-z‖^2-‖x n-z‖^2+∑ i∈Finset.range n,(a i)^2*‖g i‖^2 :=
  subgradient_weighted_lower_bound n ha hg hupdate z _
    (fun _ hi => subgradient_prefix_best_le x hi)

/- A complete running-best finite-step estimate for an explicit subgradient
orbit with bounded selected supports. The comparison point is arbitrary; no
convexity, completeness or minimizer hypothesis is needed. -/
theorem subgradient_running_best_bound {f : E → ℝ} {x g : ℕ → E} {a : ℕ → ℝ}
    (n : ℕ) (_hn : 0<n) (ha : ∀ i<n,0≤a i)
    (hg : ∀ i<n,g i∈innerProductSubdifferentialAt f (x i))
    (hupdate : ∀ i<n,x (i+1)=x i-a i • g i)
    (G : ℝ≥0) (hG : ∀ i<n,‖g i‖≤G) (z : E) :
    2*(∑ i∈Finset.range n,a i)*(sInf {v | ∃ i∈Finset.range n,f (x i)=v}-f z) ≤
      ‖x 0-z‖^2+(G:ℝ)^2*∑ i∈Finset.range n,(a i)^2 := by
  have h := subgradient_prefix_precise_bound n ha hg hupdate z
  have he : (∑ i∈Finset.range n,(a i)^2*‖g i‖^2) ≤
      (G:ℝ)^2*∑ i∈Finset.range n,(a i)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hs := pow_le_pow_left₀ (norm_nonneg (g i)) (hG i (Finset.mem_range.mp hi)) 2
    have hh := mul_le_mul_of_nonneg_left hs (sq_nonneg (a i))
    nlinarith
  nlinarith [sq_nonneg ‖x n-z‖]

/- Fixed positive steps give the usual distance-over-time plus step-error bound
for the best value in a nonempty prefix. -/
theorem subgradient_running_best_fixed_step {f : E → ℝ} {x g : ℕ → E} {t : ℝ}
    (n : ℕ) (hn : 0<n) (ht : 0<t)
    (hg : ∀ i<n,g i∈innerProductSubdifferentialAt f (x i))
    (hupdate : ∀ i<n,x (i+1)=x i-t • g i)
    (G : ℝ≥0) (hG : ∀ i<n,‖g i‖≤G) (z : E) :
    sInf {v | ∃ i∈Finset.range n,f (x i)=v}-f z ≤
      ‖x 0-z‖^2/(2*n*t)+(G:ℝ)^2*t/2 := by
  have h := subgradient_running_best_bound (a:=fun _ => t) n hn (fun i _ => ht.le)
    hg hupdate G hG z
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
  have hp : 0<2*(n:ℝ)*t := mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hn)) ht
  calc
    _ ≤ (‖x 0-z‖^2+(G:ℝ)^2*(n:ℝ)*t^2)/(2*(n:ℝ)*t) := by
      apply (le_div_iff₀ hp).mpr
      nlinarith [h]
    _ = _ := by field_simp

/- Normalized steps of a fixed positive distance give a complete finite rate.
Only the finite comparison inequalities are required of the comparison point.
No strict positivity of the support bound is assumed. -/
theorem subgradient_running_best_fixed_distance {f : E → ℝ} {x g : ℕ → E} {a : ℕ → ℝ}
    (n : ℕ) (hn : 0<n) (ha : ∀ i<n,0≤a i)
    (hg : ∀ i<n,g i∈innerProductSubdifferentialAt f (x i))
    (hupdate : ∀ i<n,x (i+1)=x i-a i • g i)
    (G : ℝ≥0) (hG : ∀ i<n,‖g i‖≤G) (z : E)
    (hmin : ∀ i<n,f z≤f (x i)) (s : ℝ) (hs : 0<s)
    (ha' : ∀ i<n,a i*‖g i‖=s) :
    sInf {v | ∃ i∈Finset.range n,f (x i)=v}-f z ≤
      (G:ℝ)*‖x 0-z‖^2/(2*n*s)+(G:ℝ)*s/2 := by
  have h := subgradient_prefix_precise_bound n ha hg hupdate z
  have he : (∑ i∈Finset.range n,(a i)^2*‖g i‖^2)=(n:ℝ)*s^2 := by
    calc
      _ = ∑ i∈Finset.range n,s^2 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [←mul_pow,ha' i (Finset.mem_range.mp hi)]
      _ = _ := by simp
  rw [he] at h
  have hw : (n:ℝ)*s ≤ (G:ℝ)*(∑ i∈Finset.range n,a i) := by
    calc
      _ = ∑ i∈Finset.range n,s := by simp
      _ ≤ ∑ i∈Finset.range n,(G:ℝ)*a i := by
        apply Finset.sum_le_sum
        intro i hi
        rw [←ha' i (Finset.mem_range.mp hi)]
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left
          (hG i (Finset.mem_range.mp hi)) (ha i (Finset.mem_range.mp hi))
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hgap : 0≤sInf {v | ∃ i∈Finset.range n,f (x i)=v}-f z :=
    sub_nonneg.mpr (subgradient_prefix_best_ge x z hn hmin)
  have hscaled := mul_le_mul_of_nonneg_left h (NNReal.coe_nonneg G)
  have hlower := mul_le_mul_of_nonneg_right hw
    (show 0≤2*(sInf {v | ∃ i∈Finset.range n,f (x i)=v}-f z) by positivity)
  have hp : 0<2*(n:ℝ)*s := mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hn)) hs
  calc
    _ ≤ ((G:ℝ)*‖x 0-z‖^2+(G:ℝ)*(n:ℝ)*s^2)/(2*(n:ℝ)*s) := by
      apply (le_div_iff₀ hp).mpr
      nlinarith [mul_nonneg (NNReal.coe_nonneg G) (sq_nonneg ‖x n-z‖)]
    _ = _ := by field_simp

/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/

module
public import ReasLib.Optimization.Proximal.RealValued.Basic
public import ReasLib.Analysis.Convex.Subdifferential.Within.Real
public import ReasLib.Analysis.Convex.Subdifferential.ContinuousSum
public import ReasLib.Analysis.Convex.Subdifferential.Within.Calculus
public import ReasLib.Analysis.Convex.Subdifferential.Within.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Convex.Mul

/-!
# Proximal optimality for real-valued convex functions

A point `u` is proximal to `x` for a convex real-valued function exactly
when the continuous linear functional represented by `x - u` is a subgradient
at `u`. At a differentiability point, this is the equation identifying the
Fréchet derivative with that residual functional. The proof differentiates
the squared-distance penalty and uses the convex subdifferential sum rule.
-/

public section
open Set InnerProductSpace
open scoped Pointwise

private lemma halfNormSubSq_hasFDerivAt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x u:E) :
    HasFDerivAt (fun v=>‖v-x‖^2/2) (toDualMap ℝ E (u-x)) u := by
  convert! ((((hasFDerivAt_id u).sub_const x).norm_sq).const_mul (1/2:ℝ)) using 1
  · ext v; dsimp; ring
  · ext v
    simp [toDualMap_apply_apply]

private lemma halfNormSubSq_convex {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x:E) :
    ConvexOn ℝ univ (fun v=>‖v-x‖^2/2) := by
  have h := ConvexOn.smul (show (0:ℝ)≤1/2 by norm_num)
    ((convexOn_dist x convex_univ).pow (fun _ _=>dist_nonneg) 2)
  simpa only [Pi.pow_apply,smul_eq_mul,dist_eq_norm,div_eq_mul_inv,mul_comm,one_mul] using h

/-- The real proximal relation is equivalent to its continuous-dual subgradient inclusion. -/
theorem mem_prox_toEReal_iff_dual_subgradient {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f:E→ℝ} {x u:E} (hf:ConvexOn ℝ univ f) :
    u∈prox[f.toEReal] x ↔ toDualMap ℝ E (x-u)∈subdifferentialAt f u := by
  let q : E→ℝ := fun v=>‖v-x‖^2/2
  have hq : ConvexOn ℝ univ q := halfNormSubSq_convex x
  have hd : HasFDerivAt q (toDualMap ℝ E (u-x)) u := halfNormSubSq_hasFDerivAt x u
  rw [mem_prox_toEReal_iff,← zero_mem_subdifferentialWithinAt_iff,subdifferentialWithinAt_univ]
  have heq : (fun v=>f v+‖v-x‖^2/2)=q+f := by funext v; exact add_comm _ _
  rw [heq,subdifferentialAt_add_eq_of_continuousAt hq hf hd.continuousAt]
  have hs : subdifferentialAt q u={toDualMap ℝ E (u-x)} := by
    rw [← subdifferentialWithinAt_univ]
    exact subdifferentialWithinAt_eq_singleton (by simp) hq hd
  rw [hs]
  have hneg : -(toDualMap ℝ E (u-x))=toDualMap ℝ E (x-u) := by
    rw [← map_neg,neg_sub]
  constructor
  · intro h
    obtain ⟨p,hp,r,hr,he⟩ := Set.mem_add.mp h
    obtain rfl := Set.mem_singleton_iff.mp hp
    have heq : r = -(toDualMap ℝ E (u-x)) := by
      calc
        r = 0 - toDualMap ℝ E (u-x) := by rw [← he]; abel
        _ = _ := zero_sub _
    rwa [heq,hneg] at hr
  · intro h
    refine Set.mem_add.mpr ⟨toDualMap ℝ E (u-x),Set.mem_singleton _,
      toDualMap ℝ E (x-u),h,?_⟩
    rw [← hneg,add_neg_cancel]

/-- At a differentiability point, proximal optimality is a pointwise derivative equation. -/
theorem mem_prox_toEReal_iff_fderiv_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f:E→ℝ} {x u:E} {p:StrongDual ℝ E}
    (hf:ConvexOn ℝ univ f) (hd:HasFDerivAt f p u) :
    u∈prox[f.toEReal] x ↔ p=toDualMap ℝ E (x-u) := by
  rw [mem_prox_toEReal_iff_dual_subgradient hf,← subdifferentialWithinAt_univ,
    subdifferentialWithinAt_eq_singleton (by simp) hf hd,Set.mem_singleton_iff]
  exact eq_comm

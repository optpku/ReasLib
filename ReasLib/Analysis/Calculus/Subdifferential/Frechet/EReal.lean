/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
-/

module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Instances.EReal.Lemmas
public import ReasLib.Analysis.Calculus.Subdifferential.Frechet.Defs
public import ReasLib.Analysis.Calculus.Subdifferential.Frechet.Smooth

/-!
# Fréchet subgradients of extended-real functions

At a point with finite function value, a Fréchet subgradient gives a local
affine lower bound up to any positive multiple of the displacement norm.
The inequality is taken in the extended reals. The subdifferential is
empty at either infinite value and agrees with the real-valued construction
for a function coerced from the reals.

A finite-valued local minimum has zero as a Fréchet subgradient. Adding a
differentiable real-valued term translates the subdifferential by its
derivative, and multiplying the objective by a positive scalar scales
the subgradients accordingly.
-/

@[expose] public section

section

open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} {x : E}


/- Finite base value and an extended-real support inequality; no `toReal` outside the base. -/
def frechetSubdifferential (f : E → EReal) (x : E) : Set (StrongDual ℝ E) :=
  {p | ∃ r : ℝ, f x = (r : EReal) ∧ ∀ ε > 0, ∀ᶠ y in 𝓝 x,
    ((r + p (y-x) - ε*‖y-x‖ : ℝ) : EReal) ≤ f y}

theorem frechetSubdifferential_coe (f : E → ℝ) (x : E) :
    frechetSubdifferential (fun y => (f y : EReal)) x = frechetSubdifferentialAt f x := by
  ext p
  constructor
  · rintro ⟨r,hr,hp⟩
    have he : r = f x := (EReal.coe_injective hr).symm
    subst r
    intro ε hε
    filter_upwards [hp ε hε] with y hy
    have h := EReal.coe_le_coe_iff.mp hy
    linarith
  · intro hp
    refine ⟨f x,rfl,fun ε hε => ?_⟩
    filter_upwards [hp ε hε] with y hy
    exact EReal.coe_le_coe_iff.mpr (by linarith)

theorem frechetSubdifferential_eq_empty_of_eq_bot {f : E → EReal} (hx : f x = ⊥) :
    frechetSubdifferential f x = ∅ := by
  ext p
  simp [frechetSubdifferential,hx]

theorem frechetSubdifferential_eq_empty_of_eq_top {f : E → EReal} (hx : f x = ⊤) :
    frechetSubdifferential f x = ∅ := by
  ext p
  simp [frechetSubdifferential,hx]

variable {g : E → ℝ} {p q : StrongDual ℝ E}

/- A local minimum at a finite extended-real value has zero as a Fréchet subgradient. -/
theorem IsLocalMin.zero_mem_frechetSubdifferential {F : E → EReal}
    (hmin : IsLocalMin F x) (hfinite : ∃ r : ℝ, F x = (r : EReal)) :
    (0 : StrongDual ℝ E) ∈ frechetSubdifferential F x := by
  obtain ⟨r,hr⟩ := hfinite
  refine ⟨r,hr,fun ε hε => ?_⟩
  filter_upwards [hmin] with y hy
  apply le_trans (b := (r : EReal))
  · apply EReal.coe_le_coe_iff.mpr
    simp only [ContinuousLinearMap.zero_apply]
    nlinarith [norm_nonneg (y-x)]
  · simpa only [hr] using hy

/- Adding a real-valued local support preserves an extended-real local support. -/
theorem add_real_mem_frechetSubdifferential {F : E → EReal}
    (hp : p ∈ frechetSubdifferential F x)
    (hq : q ∈ frechetSubdifferentialAt g x) :
    p+q ∈ frechetSubdifferential (fun y => F y+(g y : EReal)) x := by
  obtain ⟨r,hr,hp⟩ := hp
  refine ⟨r+g x,by dsimp only; rw [hr,EReal.coe_add],fun ε hε => ?_⟩
  filter_upwards [hp (ε/2) (half_pos hε),hq (ε/2) (half_pos hε)] with y hy hz
  have hreal : g x+q (y-x)-(ε/2)*‖y-x‖ ≤ g y := by linarith
  have hh := add_le_add hy (EReal.coe_le_coe_iff.mpr hreal)
  convert hh using 1
  simp only [←EReal.coe_add,ContinuousLinearMap.add_apply]
  congr 1
  ring

/- A differentiable real perturbation translates extended-real Fréchet supports.
No separate finiteness, convexity or completeness hypothesis is needed. -/
theorem HasFDerivAt.mem_frechetSubdifferential_add_real_iff {F : E → EReal}
    (hg : HasFDerivAt g p x) :
    q ∈ frechetSubdifferential (fun y => F y+(g y : EReal)) x ↔
      q-p ∈ frechetSubdifferential F x := by
  constructor
  · intro hq
    have h := add_real_mem_frechetSubdifferential hq
      (hasFDerivAt_iff_mem_frechetSubdifferentialAt.mp hg).2
    have he : (fun y => (F y+(g y : EReal))+((-g) y : EReal)) = F := by
      funext y
      simp only [Pi.neg_apply,add_assoc,←EReal.coe_add,add_neg_cancel,EReal.coe_zero,add_zero]
    simpa only [he,sub_eq_add_neg] using h
  · intro hq
    have h := add_real_mem_frechetSubdifferential hq
      (hasFDerivAt_iff_mem_frechetSubdifferentialAt.mp hg).1
    simpa only [sub_add_cancel] using h

/- Positive finite scaling transports an extended-real Fréchet support. -/
theorem smul_mem_frechetSubdifferential {F : E → EReal}
    (hp : p ∈ frechetSubdifferential F x) {c : ℝ} (hc : 0 < c) :
    c • p ∈ frechetSubdifferential (fun y => (c : EReal)*F y) x := by
  obtain ⟨r,hr,hp⟩ := hp
  refine ⟨c*r,by dsimp only; rw [hr,EReal.coe_mul],fun ε hε => ?_⟩
  filter_upwards [hp (ε/c) (div_pos hε hc)] with y hy
  have h := mul_le_mul_of_nonneg_left hy (EReal.coe_nonneg.mpr hc.le)
  convert h using 1
  simp only [←EReal.coe_mul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  congr 1
  field_simp
  <;> ring

/- A positive scalar gives an exact support correspondence; zero is excluded. -/
theorem mem_frechetSubdifferential_pos_mul_iff {F : E → EReal} {c : ℝ} (hc : 0 < c) :
    p ∈ frechetSubdifferential (fun y => (c : EReal)*F y) x ↔
      c⁻¹ • p ∈ frechetSubdifferential F x := by
  constructor
  · intro hp
    have h := smul_mem_frechetSubdifferential hp (inv_pos.mpr hc)
    have he : (fun y => ((c⁻¹ : ℝ) : EReal)*((c : EReal)*F y)) = F := by
      funext y
      rw [←mul_assoc,←EReal.coe_mul,inv_mul_cancel₀ hc.ne',EReal.coe_one,one_mul]
    simpa only [he] using h
  · intro hp
    have h := smul_mem_frechetSubdifferential hp hc
    simpa only [smul_smul,mul_inv_cancel₀ hc.ne',one_smul] using h

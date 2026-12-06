/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
-/

module

public import ReasLib.Analysis.Convex.Subdifferential
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import ReasLib.Analysis.Normed.StrongDual
public import ReasLib.Topology.Semicontinuity.EReal
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic
public import ReasLib.Order.Minimizer

/-!
# The continuous-dual subdifferential

This module restricts the algebraic subdifferential to continuous linear
functionals. Its values are closed and convex, and the subdifferential
of the norm at zero is the closed unit ball of the dual norm. For a
lower semicontinuous function, subgradient membership survives simultaneous
norm convergence of the base points and functionals. In finite dimension,
a lower-dimensional effective domain gives unbounded nonempty subdifferentials
through directions that annihilate the domain's affine span.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapters 3 and 14.
-/

@[expose] public section

universe u

section

open Bornology Metric

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The continuous-dual subdifferential is the inverse image of the algebraic subdifferential
along the coercion from continuous real-linear functionals to algebraic real-linear functionals. -/
abbrev strongDualSubdifferential (f : E → EReal) (x : E) : Set (StrongDual ℝ E) :=
  ((↑) : StrongDual ℝ E → Module.Dual ℝ E) ⁻¹' ∂ f(x)

/-- The subdifferential of a real-valued function at a point is the continuous-dual
subdifferential of its pointwise coercion to the extended reals. -/
abbrev subdifferentialAt (f : E → ℝ) (x : E) : Set (StrongDual ℝ E) :=
  strongDualSubdifferential (fun y ↦ (f y : EReal)) x

notation "∂ₛ" f "(" x ")" => strongDualSubdifferential f x

/-- A continuous real-linear functional belongs to the continuous-dual subdifferential exactly
when its underlying algebraic functional belongs to the algebraic subdifferential. -/
@[simp] theorem mem_strongDualSubdifferential
    {f : E → EReal} {x : E} {g : StrongDual ℝ E} :
    g ∈ ∂ₛ f(x) ↔ (g : Module.Dual ℝ E) ∈ ∂ f(x) :=
  Iff.rfl

/-- Membership in the subdifferential of a real-valued function is exactly the affine-support
inequality `f y ≥ f x + ξ (y - x)` for every `y`. -/
theorem mem_subdifferentialAt_iff
    (f : E → ℝ) (x : E) (ξ : StrongDual ℝ E) :
    ξ ∈ subdifferentialAt f x ↔ ∀ y : E, f y ≥ f x + ξ (y - x) := by
  rw [subdifferentialAt, mem_strongDualSubdifferential, mem_subdifferential,
    is_subgradient_at_coe_iff]
  rfl

/-- Under a continuous linear change of coordinates, a functional supports the transported
function at the transported point exactly when its pullback supports the original function. -/
theorem ContinuousLinearEquiv.mem_subdifferentialAt_comp_symm_iff
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) (h : E → ℝ) (y : E) (lam : StrongDual ℝ F) :
    lam ∈ subdifferentialAt (h ∘ e.symm) (e y) ↔
      lam.comp e.toContinuousLinearMap ∈ subdifferentialAt h y := by
  rw [mem_subdifferentialAt_iff, mem_subdifferentialAt_iff]
  constructor
  · intro hmem z
    simpa [Function.comp, map_sub] using hmem (e z)
  · intro hmem z
    simpa [Function.comp, map_sub] using hmem (e.symm z)

/-- A continuous-dual subgradient at a nonminimizer evaluates strictly negatively on the
displacement from that point to a global minimizer. -/
theorem subgradient_eval_to_minimizer_lt_zero
    {f : E → ℝ} {xk xStar : E} {gk : StrongDual ℝ E}
    (hxStar : IsMinOn f Set.univ xStar)
    (hxk : ¬ IsMinOn f Set.univ xk)
    (hgk : gk ∈ subdifferentialAt f xk) :
    gk (xStar - xk) < 0 := by
  -- Compare the affine support inequality at the minimizer with the strict objective gap.
  have h_support := (mem_subdifferentialAt_iff f xk gk).mp hgk xStar
  have h_gap := hxStar.lt_of_not_isMinOn_univ hxk
  linarith

/-- Continuous-dual subgradients at two points where the function is finite from below
satisfy the monotonicity pairing inequality. -/
theorem strongDualSubdifferential_mono
    (f : E → EReal)
    (u v : E) {gᵤ gᵥ : StrongDual ℝ E}
    (hu : gᵤ ∈ strongDualSubdifferential f u)
    (hv : gᵥ ∈ strongDualSubdifferential f v)
    (hfu_bot : f u ≠ ⊥) (hfv_bot : f v ≠ ⊥) :
    0 ≤ (gᵤ - gᵥ) (u - v) := by
  -- Route correction: without excluding `⊥`, the project's Chapter 3 subgradient predicate is too
  -- weak for monotonicity, since `f u = ⊥` makes every linear functional a subgradient at `u`.
  rw [mem_strongDualSubdifferential, mem_subdifferential,
    is_subgradient_at_iff_forall_mem_effective_domain] at hu hv
  rcases hu with ⟨hu_eff, hsub_u⟩
  rcases hv with ⟨hv_eff, hsub_v⟩
  have hu_val :
      f u = (((f u).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal (mem_effective_domain.mp hu_eff).ne hfu_bot).symm
  have hv_val :
      f v = (((f v).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal (mem_effective_domain.mp hv_eff).ne hfv_bot).symm
  -- Convert the two subgradient inequalities to real inequalities at the opposite base points.
  have huv_real : (f u).toReal + gᵤ (v - u) ≤ (f v).toReal := by
    have huv := hsub_u v hv_eff
    rw [hu_val, hv_val] at huv
    have huv' :
        ((((f u).toReal + gᵤ (v - u) : ℝ)) : EReal) ≤ (((f v).toReal : ℝ) : EReal) := by
      simpa [ge_iff_le, EReal.coe_add, add_comm, add_left_comm, add_assoc] using huv
    exact EReal.coe_le_coe_iff.mp huv'
  have hvu_real : (f v).toReal + gᵥ (u - v) ≤ (f u).toReal := by
    have hvu := hsub_v u hu_eff
    rw [hv_val, hu_val] at hvu
    have hvu' :
        ((((f v).toReal + gᵥ (u - v) : ℝ)) : EReal) ≤ (((f u).toReal : ℝ) : EReal) := by
      simpa [ge_iff_le, EReal.coe_add, add_comm, add_left_comm, add_assoc] using hvu
    exact EReal.coe_le_coe_iff.mp hvu'
  have hsum : gᵤ (v - u) + gᵥ (u - v) ≤ 0 := by
    linarith
  have hgᵤ_neg : gᵤ (v - u) = -gᵤ (u - v) := by
    have hneg : v - u = -(u - v) := by
      abel
    rw [hneg, map_neg]
  -- Re-express the dual difference on `u - v` in the monotone form obtained above.
  have hgoal_eq : (gᵤ - gᵥ) (u - v) = -(gᵤ (v - u) + gᵥ (u - v)) := by
    change gᵤ (u - v) - gᵥ (u - v) = -(gᵤ (v - u) + gᵥ (u - v))
    rw [hgᵤ_neg]
    ring
  have hgoal_nonneg : 0 ≤ -(gᵤ (v - u) + gᵥ (u - v)) := by
    linarith
  simpa [hgoal_eq] using hgoal_nonneg

/-- Each pointwise affine support inequality defines a closed subset of the strong dual. -/
private lemma isClosed_subgradientSupportHalfspace
    (f : E → EReal) (x y : E) :
    IsClosed {g : StrongDual ℝ E | f x + (((g (y - x) : ℝ) : EReal)) ≤ f y} := by
  let φ : StrongDual ℝ E → EReal := fun g ↦ f x + (((g (y - x) : ℝ) : EReal))
  have hconst : LowerSemicontinuous (fun _ : StrongDual ℝ E ↦ f x) :=
    continuous_const.lowerSemicontinuous
  have heval : Continuous fun g : StrongDual ℝ E ↦ (((g (y - x) : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp (continuous_eval_const (y - x))
  have hφ : LowerSemicontinuous φ := by
    -- Addition by the constant `f x` is lower semicontinuous because the second term is always a
    -- finite real value, so `EReal` addition is continuous at every evaluation point.
    refine hconst.add' heval.lowerSemicontinuous ?_
    intro g
    simpa [φ] using
      (EReal.continuousAt_add (p := (f x, (((g (y - x) : ℝ) : EReal))))
        (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _)))
  -- Closedness is the standard `Iic` preimage criterion for lower semicontinuous functions.
  simpa [φ] using! hφ.isClosed_preimage (f y)

/-- At a point in the effective domain, the continuous-dual subdifferential is the intersection
of the sets defined by all pointwise affine support inequalities. -/
private lemma strongDualSubdifferential_eq_iInter_supportHalfspaces
    (f : E → EReal) (x : E) (hx : x ∈ effective_domain f) :
    ∂ₛ f(x) = ⋂ y : E, {g : StrongDual ℝ E | f x + (((g (y - x) : ℝ) : EReal)) ≤ f y} := by
  ext g
  -- Rewrite bridge membership back to the owner predicate, then drop the fixed domain conjunct.
  rw [Set.mem_iInter, mem_strongDualSubdifferential, mem_subdifferential]
  simp [is_subgradient_at, hx, ge_iff_le]

/-- The continuous-dual subdifferential is the linear preimage of the algebraic subdifferential
along the canonical coercion linear map. -/
private lemma strongDualSubdifferential_linearPreimage
    (f : E → EReal) (x : E) :
    ∂ₛ f(x) =
      (ContinuousLinearMap.coeLM ℝ : StrongDual ℝ E →ₗ[ℝ] Module.Dual ℝ E) ⁻¹' ∂ f(x) := by
  -- This is only a repackaging of the defining preimage through the coercion linear map.
  rfl

-- Proof sketch: write `∂ₛ f(x)` as the intersection, over `y : E`, of the closed
-- half-spaces cut out by the affine functionals `g ↦ (g (y - x) : EReal)`, together
-- with the constant condition `x ∈ effective_domain f`; arbitrary intersections of closed sets are
-- closed.
/-- The continuous-dual subdifferential of an extended-real-valued function at any point is closed. -/
theorem isClosed_subdifferential (f : E → EReal) (x : E) :
    IsClosed (∂ₛ f(x)) := by
  by_cases hx : x ∈ effective_domain f
  · -- On the effective domain, the bridge set is an intersection of closed support half-spaces.
    rw [strongDualSubdifferential_eq_iInter_supportHalfspaces f x hx]
    exact isClosed_iInter fun y ↦ isClosed_subgradientSupportHalfspace f x y
  · -- Outside the effective domain, the owner subdifferential is empty, so its strong-dual view
    -- is empty as well.
    rw [strongDualSubdifferential_linearPreimage f x]
    simp [subdifferential_eq_empty_of_not_mem_effective_domain hx]

/-- The continuous-dual subdifferential of an extended-real-valued function at any point is convex. -/
theorem convex_strongDualSubdifferential (f : E → EReal) (x : E) :
    Convex ℝ (∂ₛ f(x)) := by
  -- Transport owner-level convexity through the canonical coercion linear map.
  rw [strongDualSubdifferential_linearPreimage f x]
  exact
    (convex_subdifferential f x).linear_preimage
      (ContinuousLinearMap.coeLM ℝ : StrongDual ℝ E →ₗ[ℝ] Module.Dual ℝ E)

/-- Membership in the continuous-dual subdifferential of the norm at the origin is equivalent
to the pointwise support inequality `g y ≤ ‖y‖`. -/
lemma mem_strongDualSubdifferential_norm_zero_iff_forall_apply_le_norm
    {g : StrongDual ℝ E} :
    g ∈ ∂ₛ(fun x : E ↦ (‖x‖ : EReal))((0 : E)) ↔ ∀ y : E, g y ≤ ‖y‖ := by
  -- Rewrite the bridge membership back to the owner predicate, then simplify the norm at `0`.
  rw [mem_strongDualSubdifferential, mem_subdifferential]
  simpa [ge_iff_le, norm_zero] using
    (is_subgradient_at_coe_iff
      (f := fun x : E ↦ ‖x‖) (x := (0 : E)) (g := (g : Module.Dual ℝ E)))

/-- A continuous-dual subgradient of the norm at the origin satisfies the pointwise estimate
`|g y| ≤ ‖y‖`. -/
lemma abs_apply_le_norm_of_mem_strongDualSubdifferential_norm_zero
    {g : StrongDual ℝ E}
    (hg : g ∈ ∂ₛ(fun x : E ↦ (‖x‖ : EReal))((0 : E))) :
    ∀ y : E, |g y| ≤ ‖y‖ := by
  intro y
  have hpos : g y ≤ ‖y‖ :=
    (mem_strongDualSubdifferential_norm_zero_iff_forall_apply_le_norm.mp hg) y
  have hneg : -g y ≤ ‖y‖ := by
    -- Evaluate the same support inequality at `-y` to recover the lower bound on `g y`.
    simpa using
      (mem_strongDualSubdifferential_norm_zero_iff_forall_apply_le_norm.mp hg) (-y)
  -- Combine the upper and lower bounds into the absolute-value estimate.
  refine abs_le.mpr ?_
  constructor
  · linarith
  · exact hpos

/-- Every continuous real-linear functional with norm at most one is a subgradient of the norm
at the origin. -/
lemma mem_strongDualSubdifferential_norm_zero_of_norm_le_one
    {g : StrongDual ℝ E} (hg : ‖g‖ ≤ 1) :
    g ∈ ∂ₛ(fun x : E ↦ (‖x‖ : EReal))((0 : E)) := by
  rw [mem_strongDualSubdifferential_norm_zero_iff_forall_apply_le_norm]
  intro y
  have hopNorm : |g y| ≤ ‖g‖ * ‖y‖ := by
    -- The operator norm controls each evaluation of the continuous linear functional `g`.
    simpa [Real.norm_eq_abs] using (g.le_opNorm y)
  have habs : |g y| ≤ ‖y‖ := by
    calc
      |g y| ≤ ‖g‖ * ‖y‖ := hopNorm
      _ ≤ 1 * ‖y‖ := by
        exact mul_le_mul_of_nonneg_right hg (norm_nonneg y)
      _ = ‖y‖ := by simp
  -- Drop from the absolute-value bound to the one-sided support inequality.
  exact (le_abs_self (g y)).trans habs

/-- The continuous-dual subdifferential of the norm at the origin is the closed unit ball of the
dual norm. -/
theorem strongDualSubdifferential_norm_zero_eq_closedBall :
    ∂ₛ(fun x : E ↦ (‖x‖ : EReal))((0 : E)) =
      closedBall (0 : StrongDual ℝ E) 1 := by
  ext g
  constructor
  · intro hg
    -- Convert subgradient membership into the pointwise absolute-value estimate and bound `‖g‖`.
    have habs : ∀ y : E, |g y| ≤ ‖y‖ :=
      abs_apply_le_norm_of_mem_strongDualSubdifferential_norm_zero hg
    rw [Metric.mem_closedBall, dist_eq_norm]
    simpa using
      (g.opNorm_le_bound zero_le_one fun y ↦ by
        simpa [Real.norm_eq_abs] using habs y)
  · intro hg
    -- Rewrite closed-ball membership as the dual norm bound and rebuild the subgradient.
    have hnorm : ‖g‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hg
    exact mem_strongDualSubdifferential_norm_zero_of_norm_le_one hnorm

/-- Membership in the norm subdifferential at the origin is equivalent to the dual norm bound
`‖g‖ ≤ 1`. -/
@[simp] theorem mem_strongDualSubdifferential_norm_zero_iff
    {g : StrongDual ℝ E} :
    g ∈ ∂ₛ(fun x : E ↦ (‖x‖ : EReal))((0 : E)) ↔ ‖g‖ ≤ 1 := by
  rw [strongDualSubdifferential_norm_zero_eq_closedBall]
  simp [Metric.mem_closedBall, dist_eq_norm]

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In finite dimensions, the continuous-dual subdifferential is the image of the algebraic
subdifferential under the canonical equivalence from algebraic to continuous linear functionals. -/
theorem strongDualSubdifferential_eq_image_subdifferential
    (f : E → EReal) (x : E) :
    ∂ₛ f(x) =
      (LinearMap.toContinuousLinearMap : (Module.Dual ℝ E) ≃ₗ[ℝ] StrongDual ℝ E) ''
        ∂ f(x) := by
  ext g
  constructor
  · intro hg
    refine ⟨(g : Module.Dual ℝ E), ?_, ?_⟩
    · simpa using hg
    · ext y
      rfl
  · rintro ⟨g, hg, rfl⟩
    simpa [mem_strongDualSubdifferential] using hg

end

section

open Bornology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous-dual subgradient membership is equivalent to the support inequality restricted
to the effective domain, together with membership of the base point in that domain. -/
lemma mem_strongDualSubdifferential_iff_forall_mem_effective_domain
    (f : E → EReal) (x : E) (g : StrongDual ℝ E) :
    g ∈ ∂ₛf(x) ↔
      x ∈ effective_domain f ∧
        ∀ y ∈ effective_domain f,
          f y ≥ f x + (((g : Module.Dual ℝ E) (y - x) : ℝ) : EReal) := by
  -- This is the public rewrite path from the strong-dual bridge back to the owner predicate.
  rw [mem_strongDualSubdifferential, mem_subdifferential,
    is_subgradient_at_iff_forall_mem_effective_domain]

section

open Filter
open scoped Topology

/-- A continuous-dual subgradient gives the affine support inequality at every point of the
effective domain. -/
lemma pointwise_subgradient_bound_on_effective_domain
    (h : E → EReal) {x z : E} {g : StrongDual ℝ E}
    (hg : g ∈ ∂ₛ h(x)) (hz : z ∈ effective_domain h) :
    h x + (((g (z - x) : ℝ) : EReal)) ≤ h z := by
  exact (mem_strongDualSubdifferential_iff_forall_mem_effective_domain h x g).mp hg |>.2 z hz

/-- For a lower semicontinuous extended-real-valued function, the support value at the limits of
convergent functional and base-point sequences is at most the liminf of the support values. -/
lemma limit_support_liminf_lower_bound
    (h : E → EReal) (hclosed : LowerSemicontinuous h) (a : ℕ → StrongDual ℝ E) (b : ℕ → E)
    {aBar : StrongDual ℝ E} {bBar z : E}
    (ha : Tendsto a atTop (𝓝 aBar))
    (hb : Tendsto b atTop (𝓝 bBar)) :
    h bBar + (((aBar (z - bBar) : ℝ) : EReal)) ≤
      Filter.liminf (fun k ↦ h (b k) + (((a k) (z - b k) : ℝ) : EReal)) atTop := by
  let v : ℕ → EReal := fun k ↦ (((a k) (z - b k) : ℝ) : EReal)
  have hh :
      h bBar ≤ Filter.liminf (fun k ↦ h (b k)) atTop :=
    lowerSemicontinuous_value_le_liminf_along_sequence h hclosed hb
  have hv :
      Tendsto v atTop (𝓝 (((aBar (z - bBar) : ℝ) : EReal))) :=
    tendsto_subgradient_pairing_ereal a b ha hb
  calc
    h bBar + (((aBar (z - bBar) : ℝ) : EReal))
        = h bBar + Filter.liminf v atTop := by
            rw [hv.liminf_eq]
    _ ≤ Filter.liminf (fun k ↦ h (b k)) atTop + Filter.liminf v atTop := by
      exact add_le_add hh le_rfl
    _ ≤ Filter.liminf (fun k ↦ h (b k) + v k) atTop := by
      simpa [v] using!
        (EReal.le_liminf_add (u := fun k ↦ h (b k)) (v := v) (f := atTop))

/-- Limits of continuous-dual subgradients and their base points preserve the affine support
inequality on the effective domain of a lower semicontinuous extended-real-valued function. -/
lemma limit_subgradient_inequality_on_effective_domain
    (h : E → EReal) (hclosed : LowerSemicontinuous h) (a : ℕ → StrongDual ℝ E) (b : ℕ → E)
    {aBar : StrongDual ℝ E} {bBar z : E}
    (hsub : ∀ k : ℕ, a k ∈ ∂ₛ h(b k))
    (ha : Tendsto a atTop (𝓝 aBar))
    (hb : Tendsto b atTop (𝓝 bBar))
    (hz : z ∈ effective_domain h) :
    h bBar + (((aBar (z - bBar) : ℝ) : EReal)) ≤ h z := by
  let u : ℕ → EReal := fun k ↦ h (b k) + (((a k) (z - b k) : ℝ) : EReal)
  have hu_le : ∀ᶠ k in atTop, u k ≤ h z := by
    exact Eventually.of_forall fun k ↦
      pointwise_subgradient_bound_on_effective_domain h (hsub k) hz
  calc
    h bBar + (((aBar (z - bBar) : ℝ) : EReal)) ≤ Filter.liminf u atTop := by
      simpa [u] using
        limit_support_liminf_lower_bound h hclosed a b ha hb (z := z)
    _ ≤ h z := Filter.liminf_le_of_frequently_le' hu_le.frequently

/-- The limit of base points of a convergent sequence of continuous-dual subgradients belongs
to the effective domain of the lower semicontinuous extended-real-valued function. -/
lemma limit_basepoint_mem_effective_domain
    (h : E → EReal) (hclosed : LowerSemicontinuous h) (a : ℕ → StrongDual ℝ E) (b : ℕ → E)
    {aBar : StrongDual ℝ E} {bBar : E}
    (hsub : ∀ k : ℕ, a k ∈ ∂ₛ h(b k))
    (ha : Tendsto a atTop (𝓝 aBar))
    (hb : Tendsto b atTop (𝓝 bBar)) :
    bBar ∈ effective_domain h := by
  have hsub0 := hsub 0
  rw [mem_strongDualSubdifferential, mem_subdifferential,
    is_subgradient_at_iff_forall_mem_effective_domain] at hsub0
  have hb0 : b 0 ∈ effective_domain h := hsub0.1
  refine mem_effective_domain.mpr <| lt_top_iff_ne_top.mpr ?_
  intro hbBar_top
  have hlimit :
      h bBar + (((aBar (b 0 - bBar) : ℝ) : EReal)) ≤ h (b 0) :=
    limit_subgradient_inequality_on_effective_domain h hclosed a b
      (z := b 0) hsub ha hb hb0
  rw [hbBar_top, EReal.top_add_coe] at hlimit
  have hb0_top : h (b 0) = ⊤ := le_antisymm le_top hlimit
  exact (mem_effective_domain.mp hb0).ne hb0_top

/-- For a lower semicontinuous extended-real-valued function, simultaneous convergence of
continuous-dual subgradients and their base points preserves subgradient membership. -/
theorem mem_strongDualSubdifferential_of_tendsto_subgradient_sequences
    (h : E → EReal) (hclosed : LowerSemicontinuous h) (a : ℕ → StrongDual ℝ E) (b : ℕ → E)
    {aBar : StrongDual ℝ E} {bBar : E}
    (hsub : ∀ k : ℕ, a k ∈ ∂ₛ h(b k))
    (ha : Tendsto a atTop (𝓝 aBar))
    (hb : Tendsto b atTop (𝓝 bBar)) :
    aBar ∈ ∂ₛ h(bBar) := by
  rw [mem_strongDualSubdifferential, mem_subdifferential,
    is_subgradient_at_iff_forall_mem_effective_domain]
  refine ⟨limit_basepoint_mem_effective_domain h hclosed a b hsub ha hb, ?_⟩
  intro z hz
  simpa [ge_iff_le] using
    limit_subgradient_inequality_on_effective_domain h hclosed a b
      (z := z) hsub ha hb hz

end

/-- Adding a scalar multiple of a continuous linear functional annihilating the direction
of the effective domain preserves continuous-dual subgradient membership. -/
lemma add_smul_mem_strongDualSubdifferential_of_annihilates_direction
    (f : E → EReal) (x : E) {g v : StrongDual ℝ E}
    (hg : g ∈ ∂ₛf(x))
    (hv : ∀ w ∈ (affineSpan ℝ (effective_domain f)).direction,
      ((v : Module.Dual ℝ E) w : ℝ) = 0)
    (β : ℝ) :
    g + β • v ∈ ∂ₛf(x) := by
  rw [mem_strongDualSubdifferential_iff_forall_mem_effective_domain] at hg ⊢
  rcases hg with ⟨hx, hg⟩
  refine ⟨hx, ?_⟩
  intro y hy
  -- Both points lie in the affine span of the effective domain, so their difference lies in the
  -- corresponding direction subspace where `v` vanishes.
  have hx_aff : x ∈ affineSpan ℝ (effective_domain f) :=
    subset_affineSpan ℝ (effective_domain f) hx
  have hy_aff : y ∈ affineSpan ℝ (effective_domain f) :=
    subset_affineSpan ℝ (effective_domain f) hy
  have hdir : y - x ∈ (affineSpan ℝ (effective_domain f)).direction := by
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hy_aff hx_aff
  have hvzero : ((v : Module.Dual ℝ E) (y - x) : ℝ) = 0 := hv (y - x) hdir
  -- Rewrite the new functional at `y - x`; the extra term disappears because the difference lies
  -- in the annihilated direction space.
  simpa [hvzero, smul_eq_mul, add_comm, add_left_comm, add_assoc] using hg y hy

variable [FiniteDimensional ℝ E]

/-- A strict dimension drop of the affine span of an effective domain gives a continuous
linear functional that vanishes on its direction and has a nonzero evaluation. -/
lemma exists_annihilating_strongDual_of_affineSpan_direction_finrank_lt
    (f : E → EReal)
    (hdim :
      Module.finrank ℝ (affineSpan ℝ (effective_domain f)).direction <
        Module.finrank ℝ E) :
    ∃ z : E, ∃ v : StrongDual ℝ E,
      v z ≠ 0 ∧
        ∀ w ∈ (affineSpan ℝ (effective_domain f)).direction,
          ((v : Module.Dual ℝ E) w : ℝ) = 0 := by
  let p : Submodule ℝ E := (affineSpan ℝ (effective_domain f)).direction
  have hp_lt : p < ⊤ := Submodule.lt_top_of_finrank_lt_finrank hdim
  have hp_ne_top : p ≠ ⊤ := ne_of_lt hp_lt
  -- Pick a vector outside the direction space so that Hahn-Banach-style extension supplies a
  -- dual vector annihilating `p` but not that witness.
  obtain ⟨z, hz⟩ : ∃ z : E, z ∉ p := by
    by_contra h
    apply hp_ne_top
    ext w
    constructor
    · intro hw
      trivial
    · intro _
      by_contra hw
      exact h ⟨w, hw⟩
  obtain ⟨η, hηz, hηker⟩ := Submodule.exists_le_ker_of_notMem hz
  let v : StrongDual ℝ E := LinearMap.toContinuousLinearMap η
  refine ⟨z, v, ?_, ?_⟩
  · -- The chosen witness remains nonzero after passing from the algebraic to the continuous dual.
    simpa [v] using hηz
  · -- Every vector in the direction lies in the kernel of the annihilator.
    intro w hw
    have hwker : w ∈ LinearMap.ker η := hηker hw
    simpa [LinearMap.mem_ker, v] using hwker

/-- In finite dimensions, a strict dimension drop of the affine span of the effective domain
makes the continuous-dual subdifferential unbounded at every point of the algebraic
subdifferential domain. -/
theorem subdifferential_unbounded_of_dim_lt
    (f : E → EReal) (x : E)
    (hdim :
      Module.finrank ℝ (affineSpan ℝ (effective_domain f)).direction <
        Module.finrank ℝ E)
    (hx : x ∈ subdifferential_domain f) :
    ¬ IsBounded (∂ₛ f(x)) := by
  -- Start from one owner-level subgradient and move it into the strong dual using finite
  -- dimensionality.
  rcases mem_subdifferential_domain.mp hx with ⟨η, hη⟩
  let g₀ : StrongDual ℝ E := LinearMap.toContinuousLinearMap η
  have hg₀ : g₀ ∈ ∂ₛf(x) := by
    simpa [g₀] using hη
  -- Codimension at least one yields a nontrivial annihilator of the affine-span direction.
  rcases exists_annihilating_strongDual_of_affineSpan_direction_finrank_lt f hdim with
    ⟨z, v, hvz, hvdir⟩
  -- The resulting affine line stays inside `∂ₛ f(x)`, so boundedness of `∂ₛ f(x)` would force
  -- boundedness of that line.
  intro hbounded
  have hline_subset : Set.range (fun β : ℝ => g₀ + β • v) ⊆ ∂ₛf(x) := by
    intro h hh
    rcases hh with ⟨β, rfl⟩
    exact add_smul_mem_strongDualSubdifferential_of_annihilates_direction f x hg₀ hvdir β
  have hline_bounded : IsBounded (Set.range fun β : ℝ => g₀ + β • v) :=
    IsBounded.subset hbounded hline_subset
  exact not_isBounded_range_add_smul_of_eval_ne_zero hvz hline_bounded

section Definition_10_64

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Membership in the norm subdifferential after the canonical bidual evaluation map is the
pointwise supporting inequality for the dual norm. -/
lemma mem_subdifferentialAt_norm_iff_eval_subgradient_inequality
    (a : StrongDual ℝ E) {x : E} :
    NormedSpace.inclusionInDoubleDual ℝ E x ∈
        subdifferentialAt (fun b : StrongDual ℝ E ↦ ‖b‖) a ↔
      ∀ b : StrongDual ℝ E, ‖b‖ ≥ ‖a‖ + ((b - a) x : ℝ) := by
  rw [subdifferentialAt, mem_strongDualSubdifferential, mem_subdifferential,
    is_subgradient_at_coe_iff]
  simp [NormedSpace.dual_def]

/-- Membership in the primal counterpart set implies the supporting inequality for the dual norm. -/
lemma mem_primalCounterparts_implies_eval_subgradient_inequality
    (a : StrongDual ℝ E) {x : E} (hx : x ∈ primalCounterparts a) :
    ∀ b : StrongDual ℝ E, ‖b‖ ≥ ‖a‖ + ((b - a) x : ℝ) := by
  rcases hx with ⟨hx_norm, hx_apply⟩
  intro b
  have hbx : b x ≤ ‖b‖ := by
    have hunit : ‖b x‖ ≤ ‖b‖ := b.unit_le_opNorm x hx_norm
    calc
      b x ≤ ‖b x‖ := le_abs_self (b x)
      _ ≤ ‖b‖ := by simpa [Real.norm_eq_abs] using hunit
  calc
    ‖a‖ + ((b - a) x : ℝ) = b x := by
      rw [ContinuousLinearMap.sub_apply, hx_apply]
      ring
    _ ≤ ‖b‖ := hbx

/-- The supporting inequality for the dual norm forces norm attainment and the unit-ball bound. -/
lemma apply_eq_norm_and_norm_le_one_of_eval_subgradient_inequality
    (a : StrongDual ℝ E) {x : E}
    (hineq : ∀ b : StrongDual ℝ E, ‖b‖ ≥ ‖a‖ + ((b - a) x : ℝ)) :
    a x = ‖a‖ ∧ ‖x‖ ≤ 1 := by
  have hzero' : ‖a‖ - a x ≤ 0 := by simpa using hineq 0
  have h_ax_ge : ‖a‖ ≤ a x := sub_nonpos.mp hzero'
  have htwo' : 2 * ‖a‖ ≥ ‖a‖ + a x := by
    calc
      2 * ‖a‖ = ‖(2 : ℝ) • a‖ := by rw [norm_smul, Real.norm_ofNat]
      _ ≥ ‖a‖ + ((((2 : ℝ) • a) - a) x : ℝ) := hineq ((2 : ℝ) • a)
      _ = ‖a‖ + a x := by
        rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]
        rw [smul_eq_mul, sub_eq_add_neg]
        ring
  have h_ax_le : a x ≤ ‖a‖ := by linarith
  have hax : a x = ‖a‖ := le_antisymm h_ax_le h_ax_ge
  have h_eval_le : ∀ b : StrongDual ℝ E, b x ≤ ‖b‖ := by
    intro b
    calc
      b x = ‖a‖ + ((b - a) x : ℝ) := by
        rw [ContinuousLinearMap.sub_apply, hax]
        ring
      _ ≤ ‖b‖ := hineq b
  have hdual_bound : ∀ b : StrongDual ℝ E, ‖b x‖ ≤ 1 * ‖b‖ := by
    intro b
    have hneg_eval : -(b x) ≤ ‖b‖ := by simpa using h_eval_le (-b)
    have habs : |b x| ≤ ‖b‖ := by
      refine abs_le.2 ?_
      constructor <;> linarith [hneg_eval, h_eval_le b]
    simpa [Real.norm_eq_abs] using habs
  have hnorm : ‖x‖ ≤ 1 :=
    NormedSpace.norm_le_dual_bound (𝕜 := ℝ) x (M := 1) (by positivity) hdual_bound
  exact ⟨hax, hnorm⟩

/-- The primal counterpart condition is equivalent to membership in the transported norm
subdifferential. -/
@[simp] theorem mem_primalCounterparts_iff_mem_subdifferentialAt_norm
    (a : StrongDual ℝ E) {x : E} :
    x ∈ primalCounterparts a ↔
      NormedSpace.inclusionInDoubleDual ℝ E x ∈
        subdifferentialAt (fun b : StrongDual ℝ E ↦ ‖b‖) a := by
  constructor
  · intro hx
    exact (mem_subdifferentialAt_norm_iff_eval_subgradient_inequality a).2
      (mem_primalCounterparts_implies_eval_subgradient_inequality a hx)
  · intro hx
    have hineq := (mem_subdifferentialAt_norm_iff_eval_subgradient_inequality a).1 hx
    rcases apply_eq_norm_and_norm_le_one_of_eval_subgradient_inequality a hineq with ⟨hax, hnorm⟩
    exact ⟨hnorm, hax⟩

/-- The primal counterpart set is the preimage of the norm subdifferential under the canonical
inclusion into the bidual. -/
theorem primalCounterparts_eq_preimage_subdifferentialAt_norm
    (a : StrongDual ℝ E) :
    primalCounterparts a =
      (NormedSpace.inclusionInDoubleDual ℝ E) ⁻¹'
        subdifferentialAt (fun b : StrongDual ℝ E ↦ ‖b‖) a := by
  ext x
  simp

end Definition_10_64

end

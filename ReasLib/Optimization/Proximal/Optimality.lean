/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Proximal.Defs
public import ReasLib.Analysis.Convex.Function
public import ReasLib.Analysis.Convex.StrongDualSubdifferential
public import ReasLib.Analysis.Convex.ProperFunction
public import ReasLib.Analysis.InnerProductSpace.Quadratic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import ReasLib.Analysis.Convex.FunctionScaling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module

/-!
# Subgradient characterization of proximal points

For a proper convex extended-real-valued function on a real inner product
space, `prox[f] x = {u}` is equivalent to the residual `x - u` representing
a subgradient at `u`. Equivalently, the pairing of the residual with
`y - u` is bounded above by `f y - f u`. Proximal membership also gives
finiteness at `u` and this supporting inequality directly. For a positively
scaled penalty, the residual divided by the scale supports the original
function on its effective domain.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 6.
-/

@[expose] public section

noncomputable section

open InnerProductSpace (toDualMap)

section
universe u
variable {E : Type u} [NormedAddCommGroup E]
open scoped Pointwise RealInnerProductSpace
variable [InnerProductSpace ℝ E]

/-- Every proximal point of a proper function belongs to its effective domain. -/
lemma proximal_point_mem_effective_domain
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f) (x : E)
    {u : E} (hu : u ∈ prox[f] x) : u ∈ effective_domain f := by
  rcases hf_proper.effective_domain_nonempty with ⟨u0, hu0_eff⟩
  have hu_min : ∀ v, proximal_objective f x u ≤ proximal_objective f x v := by
    rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hu
    exact hu
  have hu_obj : proximal_objective f x u ≤ proximal_objective f x u0 := hu_min u0
  have hu0_val : f u0 = (((f u0).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal (mem_effective_domain.mp hu0_eff).ne (hf_proper.ne_bot u0)).symm
  have hu0_obj_top : proximal_objective f x u0 < ⊤ := by
    rw [proximal_objective_apply, hu0_val]
    exact EReal.add_lt_top (EReal.coe_ne_top _) (EReal.coe_ne_top _)
  have hu_obj_top : proximal_objective f x u < ⊤ := lt_of_le_of_lt hu_obj hu0_obj_top
  have hfu_top : f u ≠ ⊤ := by
    intro hfu
    have hobj_top : proximal_objective f x u = ⊤ := by
      rw [proximal_objective_apply, hfu, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    rw [hobj_top] at hu_obj_top
    simp at hu_obj_top
  exact mem_effective_domain.mpr (lt_top_iff_ne_top.mpr hfu_top)

end

section
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped Pointwise RealInnerProductSpace
variable [InnerProductSpace ℝ E]

/-- A singleton proximal point of a proper convex function belongs to its effective domain
and its residual gives an inner-product support inequality throughout that domain. -/
lemma proximal_singleton_support
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_convex : is_convex_function f) (x u : E) (hprox : prox[f] x = {u}) :
    u ∈ effective_domain f ∧
      ∀ y ∈ effective_domain f,
        ((inner ℝ (x - u) (y - u) : ℝ) : EReal) ≤ f y - f u := by
  have hne_bot : ∀ z ∈ effective_domain f, f z ≠ ⊥ :=
    fun z _ ↦ hf_proper.ne_bot z
  have hfconvOn : ConvexOn ℝ (effective_domain f) (fun z ↦ (f z).toReal) :=
    convexOn_toReal_of_is_convex_function hf_convex hne_bot
  have hu_mem : u ∈ prox[f] x := by simpa [hprox]
  have hu_eff : u ∈ effective_domain f :=
    proximal_point_mem_effective_domain f hf_proper x hu_mem
  refine ⟨hu_eff, ?_⟩
  intro y hy_eff
  by_cases hyu : y = u
  · subst y
    have hsupport_add : ((0 : EReal) + f u) ≤ f u := by simp
    have hzero : (0 : EReal) ≤ f u - f u :=
      (EReal.le_sub_iff_add_le (.inl (hf_proper.ne_bot u))
        (.inl (mem_effective_domain.mp hu_eff).ne)).2 hsupport_add
    simpa using hzero
  · set A : ℝ := inner ℝ (x - u) (y - u) - ((f y).toReal - (f u).toReal)
    set B : ℝ := (1 / 2 : ℝ) * ‖y - u‖ ^ (2 : ℕ)
    have hA_le_tB : ∀ {t : ℝ}, 0 < t → t ≤ 1 → A ≤ t * B := by
      intro t ht_pos ht_one
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_pos.le, ht_one⟩
      let z : E := t • y + (1 - t) • u
      have hz_eff : z ∈ effective_domain f :=
        combo_mem_effective_domain_of_is_convex_function hf_convex hy_eff hu_eff ht_mem
      have hy_val : f y = (((f y).toReal : ℝ) : EReal) :=
        (EReal.coe_toReal (mem_effective_domain.mp hy_eff).ne (hf_proper.ne_bot y)).symm
      have hu_min : proximal_objective f x u ≤ proximal_objective f x z := by
        rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hu_mem
        exact hu_mem z
      have hu_val : f u = (((f u).toReal : ℝ) : EReal) :=
        (EReal.coe_toReal (mem_effective_domain.mp hu_eff).ne (hf_proper.ne_bot u)).symm
      have hz_val : f z = (((f z).toReal : ℝ) : EReal) :=
        (EReal.coe_toReal (mem_effective_domain.mp hz_eff).ne (hf_proper.ne_bot z)).symm
      have hu_obj_real :
          (f u).toReal + (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) ≤
            (f z).toReal + (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) := by
        have hu_min' := hu_min
        rw [proximal_objective_apply, proximal_objective_apply, hu_val, hz_val] at hu_min'
        have hu_min'' :
            ((((f u).toReal + (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) : ℝ)) : EReal) ≤
              ((((f z).toReal + (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) : ℝ)) : EReal) := by
          simpa [EReal.coe_add] using hu_min'
        exact EReal.coe_le_coe_iff.mp hu_min''
      have hsum : t + (1 - t) = 1 := by linarith
      have hz_conv :
          (f z).toReal ≤ t * (f y).toReal + (1 - t) * (f u).toReal :=
        hfconvOn.2 hy_eff hu_eff ht_pos.le (sub_nonneg.mpr ht_one) hsum
      have hz_sub : z - u = t • (y - u) := by
        have hz_def : z = u + t • (y - u) := by
          dsimp [z]
          rw [smul_sub]
          module
        calc
          z - u = (u + t • (y - u)) - u := by rw [hz_def]
          _ = t • (y - u) := by abel
      have hinner_smul :
          inner ℝ (u - x) (t • (y - u)) = -t * inner ℝ (x - u) (y - u) := by
        have hinner_base : inner ℝ (u - x) (y - u) = -inner ℝ (x - u) (y - u) := by
          have hneg : u - x = -(x - u) := by abel
          rw [hneg, inner_neg_left]
        rw [inner_smul_right]
        rw [hinner_base]
        ring
      have hnorm_smul :
          (1 / 2 : ℝ) * ‖t • (y - u)‖ ^ (2 : ℕ) = t ^ (2 : ℕ) * B := by
        dsimp [B]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_pos.le]
        ring
      have hz_quad :
          (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) =
            (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) - t * inner ℝ (x - u) (y - u) +
              t ^ (2 : ℕ) * B := by
        calc
          (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) =
              (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) + inner ℝ (u - x) (z - u) +
                (1 / 2 : ℝ) * ‖z - u‖ ^ (2 : ℕ) := InnerProductSpace.half_norm_sub_sq_translate x u z
          _ = (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) - t * inner ℝ (x - u) (y - u) +
                t ^ (2 : ℕ) * B := by
            rw [hz_sub, hinner_smul, hnorm_smul]
            ring
      have hstep :
          (f u).toReal + inner ℝ (x - u) (y - u) - (f y).toReal ≤ t * B := by
        nlinarith [hu_obj_real, hz_conv, hz_quad]
      simpa [A, B, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hstep
    have hB_nonneg : 0 ≤ B := by dsimp [B]; positivity
    have hA_nonpos : A ≤ 0 := by
      by_contra hA
      have hA_pos : 0 < A := lt_of_not_ge hA
      let t : ℝ := min 1 (A / (B + 1))
      have ht_pos : 0 < t := by
        dsimp [t]
        refine lt_min (by norm_num) ?_
        exact div_pos hA_pos (by linarith)
      have ht_one : t ≤ 1 := by dsimp [t]; exact min_le_left _ _
      have hAt : A ≤ t * B := hA_le_tB ht_pos ht_one
      have ht_bound : t ≤ A / (B + 1) := by dsimp [t]; exact min_le_right _ _
      have hmul_bound : t * B ≤ A * B / (B + 1) := by
        have := mul_le_mul_of_nonneg_right ht_bound hB_nonneg
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
      have hstrict : A * B / (B + 1) < A := by
        have hden_pos : 0 < B + 1 := by linarith
        field_simp [hden_pos.ne']
        nlinarith [hA_pos, hB_nonneg]
      exact (not_lt_of_ge (le_trans hAt hmul_bound)) hstrict
    have hreal : inner ℝ (x - u) (y - u) ≤ (f y).toReal - (f u).toReal := by
      dsimp [A] at hA_nonpos
      linarith
    have hsupport_add_real :
        inner ℝ (x - u) (y - u) + (f u).toReal ≤ (f y).toReal := by linarith
    have hsupport_addE :
        (((inner ℝ (x - u) (y - u) + (f u).toReal : ℝ) : EReal)) ≤
          (((f y).toReal : ℝ) : EReal) := EReal.coe_le_coe hsupport_add_real
    have hu_val : f u = (((f u).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal (mem_effective_domain.mp hu_eff).ne (hf_proper.ne_bot u)).symm
    have hy_val : f y = (((f y).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal (mem_effective_domain.mp hy_eff).ne (hf_proper.ne_bot y)).symm
    have hsupport_add :
        ((inner ℝ (x - u) (y - u) : ℝ) : EReal) + f u ≤ f y := by
      rw [hu_val, hy_val]
      simpa [EReal.coe_add] using hsupport_addE
    exact (EReal.le_sub_iff_add_le (.inl (hf_proper.ne_bot u))
      (.inl (mem_effective_domain.mp hu_eff).ne)).2 hsupport_add

end

section
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped Pointwise RealInnerProductSpace

/-- Translation identity for squared distances in a real inner-product space. -/
theorem quadratic_translate_identity (x u y : E) :
    (1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ) =
      (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) + inner ℝ (u - x) (y - u) +
        (1 / 2 : ℝ) * ‖y - u‖ ^ (2 : ℕ) :=
  InnerProductSpace.half_norm_sub_sq_translate x u y

/-- Compatibility name for the effective-domain property of proximal points. -/
theorem mem_effective_domain_of_mem_prox
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f) (x : E) {u : E}
    (hu : u ∈ prox[f] x) : u ∈ effective_domain f :=
  proximal_point_mem_effective_domain f hf_proper x hu

/-- Compatibility name for the support inequality induced by singleton proximality. -/
theorem prox_singleton_implies_effective_domain_and_inner_support
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_convex : is_convex_function f) (x u : E) (hprox : prox[f] x = {u}) :
    u ∈ effective_domain f ∧
      ∀ y ∈ effective_domain f, ((inner ℝ (x - u) (y - u) : ℝ) : EReal) ≤ f y - f u :=
  proximal_singleton_support f hf_proper hf_convex x u hprox

/-- The support inequality on the effective domain forces `u` to be the unique proximal minimizer. -/
lemma prox_eq_singleton_of_effective_domain_and_inner_support
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f) (x u : E)
    (hu : u ∈ effective_domain f)
    (hineq : ∀ y ∈ effective_domain f, ((inner ℝ (x - u) (y - u) : ℝ) : EReal) ≤ f y - f u) :
    prox[f] x = {u} := by
  have hu_val :
      f u = (((f u).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal (mem_effective_domain.mp hu).ne (hf_proper.ne_bot u)).symm
  have hu_mem : u ∈ prox[f] x := by
    -- The support inequality upgrades directly to global minimality of the proximal objective.
    rw [mem_proximal_mapping_iff, isMinOn_univ_iff]
    intro y
    by_cases hy : y ∈ effective_domain f
    · have hy_val :
          f y = (((f y).toReal : ℝ) : EReal) :=
        (EReal.coe_toReal (mem_effective_domain.mp hy).ne (hf_proper.ne_bot y)).symm
      have hsupport : ((inner ℝ (x - u) (y - u) : ℝ) : EReal) ≤ f y - f u := hineq y hy
      have hsupport_add :
          (((inner ℝ (x - u) (y - u) : ℝ)) : EReal) + f u ≤ f y :=
        (EReal.le_sub_iff_add_le (.inl (hf_proper.ne_bot u))
          (.inl (mem_effective_domain.mp hu).ne)).1 hsupport
      have hsupport_real :
          inner ℝ (x - u) (y - u) + (f u).toReal ≤ (f y).toReal := by
        have hsupport_add' := hsupport_add
        rw [hu_val, hy_val] at hsupport_add'
        have hsupport_add'' :
            ((((inner ℝ (x - u) (y - u) + (f u).toReal : ℝ)) : EReal)) ≤
              (((f y).toReal : ℝ) : EReal) := by
          simpa [EReal.coe_add] using hsupport_add'
        exact EReal.coe_le_coe_iff.mp hsupport_add''
      have hquad' :
          (1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ) =
            (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) - inner ℝ (x - u) (y - u) +
              (1 / 2 : ℝ) * ‖y - u‖ ^ (2 : ℕ) := by
        have hinner_base :
            inner ℝ (u - x) (y - u) = -inner ℝ (x - u) (y - u) := by
          rw [inner_sub_left, inner_sub_left]
          ring
        calc
          (1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ) =
              (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) + inner ℝ (u - x) (y - u) +
                (1 / 2 : ℝ) * ‖y - u‖ ^ (2 : ℕ) := quadratic_translate_identity x u y
          _ = (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) - inner ℝ (x - u) (y - u) +
                (1 / 2 : ℝ) * ‖y - u‖ ^ (2 : ℕ) := by
                  rw [hinner_base]
                  ring
      have hrest_nonneg : 0 ≤ (1 / 2 : ℝ) * ‖y - u‖ ^ (2 : ℕ) := by
        positivity
      have hobj_real :
          (f u).toReal + (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) ≤
            (f y).toReal + (1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ) := by
        have hsupport_real' :
            (f u).toReal ≤ (f y).toReal - inner ℝ (x - u) (y - u) := by
          linarith
        calc
          (f u).toReal + (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)
              ≤ (f y).toReal - inner ℝ (x - u) (y - u) +
                  (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) := by
                    linarith
          _ ≤ (f y).toReal - inner ℝ (x - u) (y - u) +
                ((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖y - u‖ ^ (2 : ℕ)) := by
                  nlinarith
          _ = (f y).toReal + (1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ) := by
                  nlinarith [hquad']
      have hobjE : ((((f u).toReal + (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) : ℝ)) : EReal) ≤
          ((((f y).toReal + (1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ) : ℝ)) : EReal) :=
        EReal.coe_le_coe hobj_real
      change
        f u + ((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) : ℝ)) : EReal) ≤
          f y + ((((1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ) : ℝ)) : EReal)
      rw [hu_val, hy_val]
      simpa [EReal.coe_add] using hobjE
    · -- Outside the effective domain, the proximal objective is `⊤`, so minimality is automatic.
      have hfy_top : f y = ⊤ := by
        have hnot : ¬ f y < ⊤ := by
          simpa [effective_domain] using hy
        exact le_antisymm le_top (not_lt.mp hnot)
      rw [proximal_objective_apply, proximal_objective_apply, hfy_top,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  refine Set.eq_singleton_iff_unique_mem.2 ?_
  constructor
  · exact hu_mem
  · intro z hz
    have hz_eff : z ∈ effective_domain f := mem_effective_domain_of_mem_prox f hf_proper x hz
    have hz_val :
        f z = (((f z).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal (mem_effective_domain.mp hz_eff).ne (hf_proper.ne_bot z)).symm
    have hz_min : proximal_objective f x z ≤ proximal_objective f x u := by
      rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hz
      exact hz u
    have hz_min_real :
        (f z).toReal + (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) ≤
          (f u).toReal + (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) := by
      have hz_min' := hz_min
      rw [proximal_objective_apply, proximal_objective_apply, hz_val, hu_val] at hz_min'
      have hz_min'' :
          ((((f z).toReal + (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) : ℝ)) : EReal) ≤
            ((((f u).toReal + (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) : ℝ)) : EReal) := by
        simpa [EReal.coe_add] using hz_min'
      exact EReal.coe_le_coe_iff.mp hz_min''
    have hsupport : ((inner ℝ (x - u) (z - u) : ℝ) : EReal) ≤ f z - f u := hineq z hz_eff
    have hsupport_add :
        (((inner ℝ (x - u) (z - u) : ℝ)) : EReal) + f u ≤ f z :=
      (EReal.le_sub_iff_add_le (.inl (hf_proper.ne_bot u))
        (.inl (mem_effective_domain.mp hu).ne)).1 hsupport
    have hsupport_real :
        inner ℝ (x - u) (z - u) + (f u).toReal ≤ (f z).toReal := by
      have hsupport_add' := hsupport_add
      rw [hu_val, hz_val] at hsupport_add'
      have hsupport_add'' :
          ((((inner ℝ (x - u) (z - u) + (f u).toReal : ℝ)) : EReal)) ≤
            (((f z).toReal : ℝ) : EReal) := by
        simpa [EReal.coe_add] using hsupport_add'
      exact EReal.coe_le_coe_iff.mp hsupport_add''
    have hquad' :
        (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) =
          (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) - inner ℝ (x - u) (z - u) +
            (1 / 2 : ℝ) * ‖z - u‖ ^ (2 : ℕ) := by
      have hinner_base :
          inner ℝ (u - x) (z - u) = -inner ℝ (x - u) (z - u) := by
        have hneg : u - x = -(x - u) := by
          abel
        rw [hneg, inner_neg_left]
      calc
        (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) =
            (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) + inner ℝ (u - x) (z - u) +
              (1 / 2 : ℝ) * ‖z - u‖ ^ (2 : ℕ) := quadratic_translate_identity x u z
        _ = (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) - inner ℝ (x - u) (z - u) +
              (1 / 2 : ℝ) * ‖z - u‖ ^ (2 : ℕ) := by
                rw [hinner_base]
                ring
    have hrest_nonneg : 0 ≤ (1 / 2 : ℝ) * ‖z - u‖ ^ (2 : ℕ) := by
      positivity
    have hnorm_sq : ‖z - u‖ ^ (2 : ℕ) = 0 := by
      have hlower :
          (f u).toReal + (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) +
              (1 / 2 : ℝ) * ‖z - u‖ ^ (2 : ℕ) ≤
            (f z).toReal + (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) := by
        nlinarith [hsupport_real, hquad']
      have hgap_le : (1 / 2 : ℝ) * ‖z - u‖ ^ (2 : ℕ) ≤ 0 := by
        nlinarith [hlower, hz_min_real]
      nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero hnorm_sq))



-- Proof sketch: extract the `(ii) ↔ (iii)` part of Theorem 6.39 by specializing the Chapter 3
-- owner theorem `is_subgradient_at_iff_forall_mem_effective_domain` to
-- `g = (toDualMap ℝ E (x - u) : Module.Dual ℝ E)` after rewriting the strong-dual clause with
-- `mem_strongDualSubdifferential`, and then rewriting
-- `toDualMap ℝ E (x - u) (y - u)` as `⟪x - u, y - u⟫`. The only extra local datum needed for the
-- converse direction is exactly the owner-domain condition `u ∈ effective_domain f`, and the
-- pointwise inequality only needs to be checked on `effective_domain f`, exactly as in the
-- Chapter 3 owner theorem. This remains a `bridge/view` reformulation of the primitive Chapter 3
-- subgradient owner, without any proximal or finite-dimensional hypotheses.
/-- For a proper function,
`toDualMap ℝ E (x - u) ∈ strongDualSubdifferential f u` is equivalent to the owner-domain
condition `u ∈ effective_domain f` together with the pointwise inequality
`⟪x - u, y - u⟫ ≤ f(y) - f(u)` on `effective_domain f`. -/
theorem toDualMap_sub_mem_strongDualSubdifferential_iff_forall_inner_le
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f) (x u : E) :
    toDualMap ℝ E (x - u) ∈ strongDualSubdifferential f u ↔
      u ∈ effective_domain f ∧
        ∀ y ∈ effective_domain f, ((inner ℝ (x - u) (y - u) : ℝ) : EReal) ≤ f y - f u := by
  -- This is exactly the Chapter 3 owner predicate rewritten through the Riesz identification.
  rw [mem_strongDualSubdifferential, mem_subdifferential,
    is_subgradient_at_iff_forall_mem_effective_domain]
  constructor
  · rintro ⟨hu, hsub⟩
    refine ⟨hu, ?_⟩
    intro y hy
    have hsupport_add :
        ((inner ℝ (x - u) (y - u) : ℝ) : EReal) + f u ≤ f y := by
      have htmp := hsub y hy
      change f y ≥ f u + (((inner ℝ (x - u) (y - u) : ℝ) : EReal)) at htmp
      simpa [ge_iff_le, add_comm, add_left_comm, add_assoc] using htmp
    exact (EReal.le_sub_iff_add_le (.inl (hf_proper.ne_bot u))
      (.inl (mem_effective_domain.mp hu).ne)).2 hsupport_add
  · rintro ⟨hu, hineq⟩
    refine ⟨hu, ?_⟩
    intro y hy
    have hsupport_add :
        ((inner ℝ (x - u) (y - u) : ℝ) : EReal) + f u ≤ f y :=
      (EReal.le_sub_iff_add_le (.inl (hf_proper.ne_bot u))
        (.inl (mem_effective_domain.mp hu).ne)).1 (hineq y hy)
    change f y ≥ f u + (((inner ℝ (x - u) (y - u) : ℝ) : EReal))
    simpa [ge_iff_le, add_comm, add_left_comm, add_assoc] using hsupport_add

-- Proof sketch: this is the local `bridge/view` form of the `(i) ↔ (ii)` part of Theorem 6.39.
-- The semantically active owner-level assumptions are exactly properness and convexity of `f`.
-- The public statement uses the Chapter 3 strong-dual bridge because `toDualMap ℝ E` already
-- lands in `StrongDual ℝ E`; the algebraic-dual reformulation is only an internal consequence via
-- `mem_strongDualSubdifferential`.
/-- For a proper convex extended-real-valued function,
`prox[f] x = {u}` is equivalent to the canonical strong-dual subgradient condition
`toDualMap ℝ E (x - u) ∈ strongDualSubdifferential f u`. -/
theorem prox_eq_singleton_iff_toDualMap_sub_mem_strongDualSubdifferential
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_convex : is_convex_function f) (x u : E) :
    prox[f] x = {u} ↔
      toDualMap ℝ E (x - u) ∈ strongDualSubdifferential f u := by
  constructor
  · intro hprox
    -- The forward direction is the support inequality bridge specialized to a singleton prox set.
    exact (toDualMap_sub_mem_strongDualSubdifferential_iff_forall_inner_le f hf_proper x u).2
      (prox_singleton_implies_effective_domain_and_inner_support f hf_proper hf_convex x u hprox)
  · intro hsub
    -- The reverse direction rebuilds the proximal singleton directly from the support inequality.
    rcases (toDualMap_sub_mem_strongDualSubdifferential_iff_forall_inner_le f hf_proper x u).1
        hsub with
      ⟨hu, hineq⟩
    exact prox_eq_singleton_of_effective_domain_and_inner_support f hf_proper x u hu hineq

-- Proof sketch: for `(i) → (ii)`, rewrite `u ∈ prox[f] x` as global minimality of the proximal
-- objective and apply the proved forward support helper; for `(ii) ↔ (iii)`, use the proper
-- strong-dual bridge above; for `(iii) → (i)`, rebuild the unique proximal point directly from the
-- support inequality.
/-- For a proper convex extended-real-valued function, the
following are equivalent for fixed `x` and `u`: (i) the proximal set `prox[f] x` is the singleton
`{u}`, (ii) the Riesz image of `x - u` belongs to the canonical strong-dual subdifferential of
`f` at `u`, and (iii) the
inequality `⟪x - u, y - u⟫ ≤ f(y) - f(u)` holds for every `y`. -/
theorem prox_eq_singleton_tfae_strongDualSubdifferential_inner_le
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_convex : is_convex_function f) (x u : E) :
    List.TFAE
      [prox[f] x = {u},
        toDualMap ℝ E (x - u) ∈ strongDualSubdifferential f u,
        ∀ y, ((inner ℝ (x - u) (y - u) : ℝ) : EReal) ≤ f y - f u] := by
  -- The main equivalence is assembled from the two canonical companion bridges.
  tfae_have 1 ↔ 2 := prox_eq_singleton_iff_toDualMap_sub_mem_strongDualSubdifferential
    f hf_proper hf_convex x u
  tfae_have 2 ↔ 3 := by
    constructor
    · intro hsub y
      rcases (toDualMap_sub_mem_strongDualSubdifferential_iff_forall_inner_le f hf_proper x u).1
          hsub with
        ⟨hu, hineq⟩
      by_cases hy : y ∈ effective_domain f
      · exact hineq y hy
      · have hfy_top : f y = ⊤ := by
          have hnot : ¬ f y < ⊤ := by
            simpa [effective_domain] using hy
          exact le_antisymm le_top (not_lt.mp hnot)
        rw [hfy_top, EReal.top_sub (mem_effective_domain.mp hu).ne]
        exact le_top
    · intro hineq_all
      rcases hf_proper.effective_domain_nonempty with ⟨y0, hy0⟩
      have hfu_top : f u ≠ ⊤ := by
        intro hfu
        have hbad : (((inner ℝ (x - u) (y0 - u) : ℝ) : EReal)) ≤ (⊥ : EReal) := by
          simpa [hfu, hf_proper.ne_bot y0] using hineq_all y0
        simpa using hbad
      have hu : u ∈ effective_domain f :=
        mem_effective_domain.mpr (lt_top_iff_ne_top.mpr hfu_top)
      exact (toDualMap_sub_mem_strongDualSubdifferential_iff_forall_inner_le f hf_proper x u).2
        ⟨hu, fun y hy ↦ hineq_all y⟩
  tfae_finish

end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped Pointwise RealInnerProductSpace

/-- A proximal point of a proper convex function belongs to its effective domain, and its
residual gives an affine support inequality throughout that domain. -/
lemma proximal_support_of_mem
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_convex : is_convex_function f) (x u : E) (hu : u ∈ prox[f] x) :
    u ∈ effective_domain f ∧
      ∀ y ∈ effective_domain f, ((inner ℝ (x - u) (y - u) : ℝ) : EReal) ≤ f y - f u := by
  have hu_eff : u ∈ effective_domain f := proximal_point_mem_effective_domain f hf_proper x hu
  refine ⟨hu_eff, ?_⟩
  intro y hy_eff
  by_cases hyu : y = u
  · -- At `y = u`, the support inequality is the trivial `0 ≤ 0`.
    subst y
    have hzero : ((0 : ℝ) : EReal) ≤ f u - f u := by
      have hsupport_add :
          ((0 : ℝ) : EReal) + f u ≤ f u := by
        simp
      exact (EReal.le_sub_iff_add_le (.inl (hf_proper.ne_bot u))
        (.inl (mem_effective_domain.mp hu_eff).ne)).2 hsupport_add
    simpa using hzero
  · set A : ℝ := inner ℝ (x - u) (y - u) - ((f y).toReal - (f u).toReal)
    set B : ℝ := (1 / 2 : ℝ) * ‖y - u‖ ^ (2 : ℕ)
    have hA_le_tB : ∀ {t : ℝ}, 0 < t → t ≤ 1 → A ≤ t * B := by
      intro t ht_pos ht_one
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_pos.le, ht_one⟩
      let z : E := t • y + (1 - t) • u
      have hz_eff : z ∈ effective_domain f :=
        combo_mem_effective_domain_of_is_convex_function hf_convex hy_eff hu_eff ht_mem
      have hy_val :
          f y = (((f y).toReal : ℝ) : EReal) :=
        (EReal.coe_toReal (mem_effective_domain.mp hy_eff).ne (hf_proper.ne_bot y)).symm
      have hu_min : proximal_objective f x u ≤ proximal_objective f x z := by
        -- Unfold the proximal membership into minimality of the penalized objective.
        rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hu
        exact hu z
      have hu_val :
          f u = (((f u).toReal : ℝ) : EReal) :=
        (EReal.coe_toReal (mem_effective_domain.mp hu_eff).ne (hf_proper.ne_bot u)).symm
      have hz_val :
          f z = (((f z).toReal : ℝ) : EReal) :=
        (EReal.coe_toReal (mem_effective_domain.mp hz_eff).ne (hf_proper.ne_bot z)).symm
      have hu_obj_real :
          (f u).toReal + (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) ≤
            (f z).toReal + (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) := by
        -- Convert proximal minimality from `EReal` to the real line at finite points.
        have hu_min' := hu_min
        rw [proximal_objective_apply, proximal_objective_apply, hu_val, hz_val] at hu_min'
        have hu_min'' :
            ((((f u).toReal + (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) : ℝ)) : EReal) ≤
              ((((f z).toReal + (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) : ℝ)) : EReal) := by
          simpa [EReal.coe_add] using hu_min'
        exact EReal.coe_le_coe_iff.mp hu_min''
      have hz_convE :
          f z ≤ (t : EReal) * f y + ((1 - t : ℝ) : EReal) * f u := by
        -- Convexity controls the objective along the segment from `u` to `y`.
        simpa [z, add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm, mul_assoc] using
          (is_convex_function_iff_segment_ineq.mp hf_convex) y hy_eff u hu_eff ht_mem
      have hz_conv :
          (f z).toReal ≤ t * (f y).toReal + (1 - t) * (f u).toReal := by
        have hz_convE' := hz_convE
        rw [hz_val, hy_val, hu_val] at hz_convE'
        have hz_convE'' :
            (((f z).toReal : ℝ) : EReal) ≤
              ((((t * (f y).toReal + (1 - t) * (f u).toReal : ℝ)) : EReal)) := by
          simpa [EReal.coe_add, EReal.coe_mul] using hz_convE'
        exact EReal.coe_le_coe_iff.mp hz_convE''
      have hz_sub : z - u = t • (y - u) := by
        have hz_def : z = u + t • (y - u) := by
          dsimp [z]
          rw [smul_sub]
          module
        calc
          z - u = (u + t • (y - u)) - u := by rw [hz_def]
          _ = t • (y - u) := by
            abel
      have hinner_smul :
          inner ℝ (u - x) (t • (y - u)) = -t * inner ℝ (x - u) (y - u) := by
        have hinner_base :
            inner ℝ (u - x) (y - u) = -inner ℝ (x - u) (y - u) := by
          have hneg : u - x = -(x - u) := by
            abel
          rw [hneg, inner_neg_left]
        rw [inner_smul_right]
        rw [hinner_base]
        ring
      have hnorm_smul :
          (1 / 2 : ℝ) * ‖t • (y - u)‖ ^ (2 : ℕ) = t ^ (2 : ℕ) * B := by
        dsimp [B]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_pos.le]
        ring
      have hz_quad :
          (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) =
            (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) - t * inner ℝ (x - u) (y - u) +
              t ^ (2 : ℕ) * B := by
        -- The quadratic identity isolates the linear support term plus a `t^2` remainder.
        calc
          (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) =
              (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) + inner ℝ (u - x) (z - u) +
                (1 / 2 : ℝ) * ‖z - u‖ ^ (2 : ℕ) :=
                  InnerProductSpace.half_norm_sub_sq_translate x u z
          _ = (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) - t * inner ℝ (x - u) (y - u) +
                t ^ (2 : ℕ) * B := by
            rw [hz_sub, hinner_smul, hnorm_smul]
            ring
      have hstep :
          (f u).toReal + inner ℝ (x - u) (y - u) - (f y).toReal ≤ t * B := by
        nlinarith [hu_obj_real, hz_conv, hz_quad]
      simpa [A, B, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hstep
    have hB_nonneg : 0 ≤ B := by
      dsimp [B]
      positivity
    have hA_nonpos : A ≤ 0 := by
      by_contra hA
      have hA_pos : 0 < A := lt_of_not_ge hA
      let t : ℝ := min 1 (A / (B + 1))
      have ht_pos : 0 < t := by
        dsimp [t]
        refine lt_min (by norm_num) ?_
        have hden_pos : 0 < B + 1 := by
          linarith
        exact div_pos hA_pos hden_pos
      have ht_one : t ≤ 1 := by
        dsimp [t]
        exact min_le_left _ _
      have hAt : A ≤ t * B := hA_le_tB ht_pos ht_one
      have ht_bound : t ≤ A / (B + 1) := by
        dsimp [t]
        exact min_le_right _ _
      have hmul_bound : t * B ≤ A * B / (B + 1) := by
        have := mul_le_mul_of_nonneg_right ht_bound hB_nonneg
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
      have hstrict : A * B / (B + 1) < A := by
        have hden_pos : 0 < B + 1 := by
          linarith
        field_simp [hden_pos.ne']
        nlinarith [hA_pos, hB_nonneg]
      exact (not_lt_of_ge (le_trans hAt hmul_bound)) hstrict
    have hreal :
        inner ℝ (x - u) (y - u) ≤ (f y).toReal - (f u).toReal := by
      dsimp [A] at hA_nonpos
      linarith
    have hsupport_add_real :
        inner ℝ (x - u) (y - u) + (f u).toReal ≤ (f y).toReal := by
      linarith
    have hsupport_addE :
        ((((inner ℝ (x - u) (y - u) + (f u).toReal : ℝ)) : EReal)) ≤
          (((f y).toReal : ℝ) : EReal) := EReal.coe_le_coe hsupport_add_real
    have hu_val :
        f u = (((f u).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal (mem_effective_domain.mp hu_eff).ne (hf_proper.ne_bot u)).symm
    have hy_val :
        f y = (((f y).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal (mem_effective_domain.mp hy_eff).ne (hf_proper.ne_bot y)).symm
    have hsupport_add :
        (((inner ℝ (x - u) (y - u) : ℝ)) : EReal) + f u ≤ f y := by
      rw [hu_val, hy_val]
      simpa [EReal.coe_add] using hsupport_addE
    exact (EReal.le_sub_iff_add_le (.inl (hf_proper.ne_bot u))
      (.inl (mem_effective_domain.mp hu_eff).ne)).2 hsupport_add

/-- A proximal point of a positively scaled proper convex function lies in the original
effective domain, and its inverse-scaled residual supports the original function there. -/
lemma scaled_proximal_support_of_mem
    (g : E → EReal) (hg_proper : IsProperExtendedRealFunction g)
    (hg_convex : is_convex_function g)
    (c : PosReal) {x u : E}
    (hu : u ∈ prox[((c : EReal) • g)] x) :
    u ∈ effective_domain g ∧
      ∀ y ∈ effective_domain g,
        ((inner ℝ ((1 / c : ℝ) • (x - u)) (y - u) : ℝ) : EReal) ≤ g y - g u := by
  let gScaled : E → EReal := ((c : EReal) • g)
  have hgScaled_proper : IsProperExtendedRealFunction gScaled :=
    scaled_function_proper_of_pos g c hg_proper
  have hgScaled_convex : is_convex_function gScaled :=
    scaled_function_convex_of_pos g c hg_proper hg_convex
  obtain ⟨hu_eff_scaled, hsupport_scaled⟩ :=
    proximal_support_of_mem gScaled hgScaled_proper hgScaled_convex x u hu
  have hu_eff : u ∈ effective_domain g :=
    (mem_effective_domain_scaled_function_iff g c hg_proper u).mp hu_eff_scaled
  refine ⟨hu_eff, ?_⟩
  intro y hy
  have hy_scaled : y ∈ effective_domain gScaled :=
    (mem_effective_domain_scaled_function_iff g c hg_proper y).mpr hy
  have hu_val :
      g u = (((g u).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal (mem_effective_domain.mp hu_eff).ne (hg_proper.ne_bot u)).symm
  have hy_val :
      g y = (((g y).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal (mem_effective_domain.mp hy).ne (hg_proper.ne_bot y)).symm
  have hu_scaled_val :
      gScaled u = (((((c : ℝ) * (g u).toReal : ℝ)) : ℝ) : EReal) := by
    have htoReal : (gScaled u).toReal = (c : ℝ) * (g u).toReal :=
      scaled_function_value_toReal_eq_mul g c u hu_eff
    calc
      gScaled u = (((gScaled u).toReal : ℝ) : EReal) := by
        rw [EReal.coe_toReal (mem_effective_domain.mp hu_eff_scaled).ne (hgScaled_proper.ne_bot u)]
      _ = (((((c : ℝ) * (g u).toReal : ℝ)) : ℝ) : EReal) := by
        exact congrArg (fun r : ℝ ↦ ((r : ℝ) : EReal)) htoReal
  have hy_scaled_val :
      gScaled y = (((((c : ℝ) * (g y).toReal : ℝ)) : ℝ) : EReal) := by
    have htoReal : (gScaled y).toReal = (c : ℝ) * (g y).toReal :=
      scaled_function_value_toReal_eq_mul g c y hy
    calc
      gScaled y = (((gScaled y).toReal : ℝ) : EReal) := by
        rw [EReal.coe_toReal (mem_effective_domain.mp hy_scaled).ne (hgScaled_proper.ne_bot y)]
      _ = (((((c : ℝ) * (g y).toReal : ℝ)) : ℝ) : EReal) := by
        exact congrArg (fun r : ℝ ↦ ((r : ℝ) : EReal)) htoReal
  have hsupport_real :
      inner ℝ (x - u) (y - u) ≤ (c : ℝ) * ((g y).toReal - (g u).toReal) := by
    have hsupportE := hsupport_scaled y hy_scaled
    rw [hu_scaled_val, hy_scaled_val] at hsupportE
    have hsupportE' :
        (((inner ℝ (x - u) (y - u) : ℝ)) : EReal) ≤
          ((((c : ℝ) * ((g y).toReal - (g u).toReal) : ℝ)) : EReal) := by
      simpa [EReal.coe_sub, mul_sub_left_distrib] using hsupportE
    exact EReal.coe_le_coe_iff.mp hsupportE'
  have hsupport_div :
      inner ℝ ((1 / c : ℝ) • (x - u)) (y - u) ≤ (g y).toReal - (g u).toReal := by
    have hscaled :
        (1 / c : ℝ) * inner ℝ (x - u) (y - u) ≤
          (1 / c : ℝ) * ((c : ℝ) * ((g y).toReal - (g u).toReal)) := by
      exact
        mul_le_mul_of_nonneg_left hsupport_real
          (by
            simpa [one_div] using
              inv_nonneg.mpr (show 0 ≤ (c : ℝ) by exact le_of_lt c.2))
    have hcancel :
        (1 / c : ℝ) * ((c : ℝ) * ((g y).toReal - (g u).toReal)) =
          (g y).toReal - (g u).toReal := by
      field_simp [show (c : ℝ) ≠ 0 by exact_mod_cast c.2.ne']
    calc
      inner ℝ ((1 / c : ℝ) • (x - u)) (y - u)
          = (1 / c : ℝ) * inner ℝ (x - u) (y - u) := by
            simpa using inner_smul_left (x - u) (y - u) (1 / c : ℝ)
      _ ≤ (1 / c : ℝ) * ((c : ℝ) * ((g y).toReal - (g u).toReal)) := hscaled
      _ = (g y).toReal - (g u).toReal := hcancel
  have hsupport_realE :
      (((inner ℝ ((1 / c : ℝ) • (x - u)) (y - u) : ℝ)) : EReal) ≤
        (((((g y).toReal - (g u).toReal : ℝ)) : EReal)) :=
    EReal.coe_le_coe hsupport_div
  rw [hy_val, hu_val]
  simpa [EReal.coe_sub] using hsupport_realE

end

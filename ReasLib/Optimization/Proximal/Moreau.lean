/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Proper
public import ReasLib.Analysis.Convex.Conjugate.FenchelYoung
public import ReasLib.Analysis.Convex.FunctionScaling
public import ReasLib.Optimization.Proximal.Basic
public import ReasLib.Optimization.Proximal.Defs
public import ReasLib.Optimization.Proximal.Optimality
public import ReasLib.Optimization.Proximal.Existence
public import ReasLib.Optimization.Proximal.Affine

/-!
# Moreau decomposition

For a proper lower semicontinuous convex function on a proper real inner
product space, the proximal sets of the function and its primal Fenchel
conjugate sum to the singleton containing the base point. The scaled identity
uses reciprocal weights and evaluates the dual proximal mapping at the
rescaled base point. In finite dimensions the Moreau envelopes of the
function and its conjugate at reciprocal scales sum to the quadratic kernel.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 6.
-/

universe u

noncomputable section

open InnerProductSpace (toDualMap)
open scoped Pointwise

private lemma positive_mul_sSup_range {ι : Sort*} (α : ℝ) (hα : 0 < α)
    (φ : ι → EReal) :
    sSup (Set.range fun i ↦ (α : EReal) * φ i) =
      (α : EReal) * sSup (Set.range φ) := by
  have hαE : (0 : EReal) < (α : EReal) := by exact_mod_cast hα
  have hRange :
      Set.range (fun i ↦ (α : EReal) * φ i) =
        (fun x : EReal ↦ (α : EReal) * x) '' Set.range φ := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨φ i, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
  have hMon : Monotone (fun x : EReal ↦ (α : EReal) * x) := by
    intro a b hab
    exact mul_le_mul_of_nonneg_left hab hαE.le
  have hBot : (fun x : EReal ↦ (α : EReal) * x) ⊥ = ⊥ := by
    simpa using EReal.coe_mul_bot_of_pos hα
  have hCont :
      ContinuousAt (fun x : EReal ↦ (α : EReal) * x) (sSup (Set.range φ)) := by
    simpa using!
      (EReal.Tendsto.const_mul (a := (α : EReal)) (b := sSup (Set.range φ))
        continuousAt_id.tendsto
        (Or.inl (EReal.coe_ne_bot α)) (Or.inl (EReal.coe_ne_top α)))
  calc
    sSup (Set.range fun i ↦ (α : EReal) * φ i)
        = sSup ((fun x : EReal ↦ (α : EReal) * x) '' Set.range φ) := by rw [hRange]
    _ = (α : EReal) * sSup (Set.range φ) := by
      symm
      exact hMon.map_sSup_of_continuousAt (s := Set.range φ) hCont hBot

private lemma positive_mul_sub (α : ℝ) (hα : 0 < α) (a b : EReal) :
    (α : EReal) * (a - b) = (α : EReal) * a - (α : EReal) * b := by
  have hαE : (0 : EReal) ≤ (α : EReal) := by exact_mod_cast hα.le
  rw [sub_eq_add_neg, EReal.left_distrib_of_nonneg_of_ne_top hαE (EReal.coe_ne_top α),
    mul_neg, sub_eq_add_neg]

private lemma dual_pairing_eq_positive_mul_inv_smul (α : ℝ) (hα : 0 < α)
    {E : Type u} [AddCommGroup E] [Module ℝ E]
    (y : Module.Dual ℝ E) (x : E) :
    (y x : EReal) =
      (α : EReal) * ((((1 / α) • y) x : ℝ) : EReal) := by
  symm
  calc
    (α : EReal) * ((((1 / α) • y) x : ℝ) : EReal)
        = ((α * (((1 / α) • y) x : ℝ) : ℝ) : EReal) := by rw [← EReal.coe_mul]
    _ = (y x : EReal) := by
      congr 1
      simp [LinearMap.smul_apply, smul_eq_mul, one_div, hα.ne']

private theorem conjugate_function_pos_real_mul
    {E : Type u} [AddCommGroup E] [Module ℝ E]
    (f : E → EReal) (α : ℝ) (hα : 0 < α) :
    conjugate_function (fun x ↦ (α : EReal) * f x) =
      fun y ↦ (α : EReal) * conjugate_function f ((1 / α) • y) := by
  funext y
  rw [conjugate_function_apply, conjugate_function_apply]
  have hIntegrand :
      (fun x : E ↦ (y x : EReal) - (α : EReal) * f x) =
        fun x : E ↦ (α : EReal) *
          (((((1 / α) • y) x : ℝ) : EReal) - f x) := by
    funext x
    calc
      (y x : EReal) - (α : EReal) * f x
          = (α : EReal) * ((((1 / α) • y) x : ℝ) : EReal) -
              (α : EReal) * f x :=
            congrArg (fun z : EReal ↦ z - (α : EReal) * f x)
              (dual_pairing_eq_positive_mul_inv_smul α hα y x)
      _ = (α : EReal) *
            (((((1 / α) • y) x : ℝ) : EReal) - f x) := by
              rw [← positive_mul_sub α hα]
  rw [hIntegrand, positive_mul_sSup_range α hα]

private theorem conjugate_function_primal_pos_real_mul
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) (α : ℝ) (hα : 0 < α) :
    conjugate_function_primal (((α : EReal) • f)) =
      fun y ↦ (α : EReal) * (conjugate_function_primal f) ((1 / α) • y) := by
  funext y
  simpa [conjugate_function_primal_apply, Pi.smul_apply, smul_eq_mul] using!
    congrFun (conjugate_function_pos_real_mul f α hα) (toDualMap ℝ E y)

/-- The proximal mapping of the conjugate of a positively scaled proper closed convex function is
the residual singleton determined by its primal proximal point. -/
public theorem prox_scaled_function_conjugate_eq_singleton_residual
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (lam : {r : ℝ // 0 < r}) (x u : E)
    (hprox : prox[((lam : EReal) • f)] x = {u}) :
    prox[conjugate_function_primal ((lam : EReal) • f)] x = {x - u} := by
  let g : E → EReal := ((lam : EReal) • f)
  have hprox_g : prox[g] x = {u} := by simpa [g] using hprox
  rcases scaled_function_proper_closed_convex_of_pos f hf_proper hf_closed hf_convex lam with
    ⟨hg_proper, _, hg_convex⟩
  rcases proximal_singleton_support g hg_proper hg_convex x u hprox_g with
    ⟨hu_eff, hu_support⟩
  have hu_val : g u = (((g u).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal (mem_effective_domain.mp hu_eff).ne (hg_proper.ne_bot u)).symm
  have hsub_alg : (toDualMap ℝ E (x - u) : Module.Dual ℝ E) ∈ ∂ g(u) := by
    rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain]
    refine ⟨hu_eff, ?_⟩
    intro y hy
    have hsupport := hu_support y hy
    have hsupport_add :
        ((inner ℝ (x - u) (y - u) : ℝ) : EReal) + g u ≤ g y :=
      (EReal.le_sub_iff_add_le (.inl (hg_proper.ne_bot u))
        (.inl (mem_effective_domain.mp hu_eff).ne)).1 hsupport
    change g y ≥ g u + ((((toDualMap ℝ E (x - u) : Module.Dual ℝ E) (y - u) : ℝ) : EReal))
    simpa [InnerProductSpace.toDualMap_apply_apply, ge_iff_le,
      inner_sub_left, add_comm, add_left_comm, add_assoc] using hsupport_add
  have hconj_le :
      conjugate_function g (toDualMap ℝ E (x - u) : Module.Dual ℝ E) ≤
        (toDualMap ℝ E (x - u) u : EReal) - g u :=
    conjugate_function_le_pairing_sub_of_mem_subdifferential g hg_proper hsub_alg
  have hfenchel_lower :
      (toDualMap ℝ E (x - u) u : EReal) ≤
        g u + conjugate_function g (toDualMap ℝ E (x - u) : Module.Dual ℝ E) := by
    simpa [ge_iff_le] using
      (fenchel_inequality g u (toDualMap ℝ E (x - u) : Module.Dual ℝ E) hg_proper)
  have hfenchel_upper :
      conjugate_function g (toDualMap ℝ E (x - u) : Module.Dual ℝ E) + g u ≤
        (toDualMap ℝ E (x - u) u : EReal) := EReal.add_le_of_le_sub hconj_le
  have hfenchel_eq :
      (toDualMap ℝ E (x - u) u : EReal) =
        g u + conjugate_function g (toDualMap ℝ E (x - u) : Module.Dual ℝ E) :=
    le_antisymm hfenchel_lower (by simpa [add_comm] using hfenchel_upper)
  rw [hu_val] at hfenchel_eq
  have hdual_point_eq :
      (conjugate_function_primal g) (x - u) =
        (((inner ℝ (x - u) u - (g u).toReal : ℝ)) : EReal) := by
    rw [conjugate_function_primal_apply]
    have hsum :
        conjugate_function g (toDualMap ℝ E (x - u) : Module.Dual ℝ E) +
          (((g u).toReal : ℝ) : EReal) =
          (toDualMap ℝ E (x - u) u : EReal) := by
      rw [add_comm]
      exact hfenchel_eq.symm
    have htmp :
        conjugate_function g (toDualMap ℝ E (x - u) : Module.Dual ℝ E) =
          (toDualMap ℝ E (x - u) u : EReal) - (((g u).toReal : ℝ) : EReal) := by
      calc
        conjugate_function g (toDualMap ℝ E (x - u) : Module.Dual ℝ E) =
            conjugate_function g (toDualMap ℝ E (x - u) : Module.Dual ℝ E) +
              (((g u).toReal : ℝ) : EReal) - (((g u).toReal : ℝ) : EReal) := by
              simpa using
                (EReal.add_sub_cancel_right
                  (a := conjugate_function g (toDualMap ℝ E (x - u) : Module.Dual ℝ E))
                  (b := (g u).toReal)).symm
        _ = (toDualMap ℝ E (x - u) u : EReal) -
              (((g u).toReal : ℝ) : EReal) := by rw [hsum]
    have htmp' :
        conjugate_function g (toDualMap ℝ E (x - u) : Module.Dual ℝ E) =
          ((inner ℝ (x - u) u : ℝ) : EReal) - (((g u).toReal : ℝ) : EReal) := by
      simpa only [InnerProductSpace.toDualMap_apply_apply] using htmp
    simpa only [EReal.coe_sub] using htmp'
  have hx_sub_u_eff : x - u ∈ effective_domain (conjugate_function_primal g) := by
    rw [mem_effective_domain, hdual_point_eq]
    exact EReal.coe_lt_top _
  have hg_dual_proper : IsProperExtendedRealFunction (conjugate_function_primal g) :=
    conjugate_function_primal_proper_of_proper_convex g hg_proper hg_convex
  have hx_sub_u_val :
      (conjugate_function_primal g) (x - u) =
        (((((conjugate_function_primal g) (x - u)).toReal : ℝ) : EReal)) :=
    (EReal.coe_toReal (mem_effective_domain.mp hx_sub_u_eff).ne
      (hg_dual_proper.ne_bot (x - u))).symm
  have hsupport_dual :
      ∀ z ∈ effective_domain (conjugate_function_primal g),
        ((inner ℝ (u) (z - (x - u)) : ℝ) : EReal) ≤
          (conjugate_function_primal g) z - (conjugate_function_primal g) (x - u) := by
    intro z hz_eff
    have hz_val :
        (conjugate_function_primal g) z =
          (((((conjugate_function_primal g) z).toReal : ℝ) : EReal)) :=
      (EReal.coe_toReal (mem_effective_domain.mp hz_eff).ne
        (hg_dual_proper.ne_bot z)).symm
    have hfenchel_z :
        ((inner ℝ z u : ℝ) : EReal) ≤ g u + (conjugate_function_primal g) z := by
      simpa [ge_iff_le, add_comm, conjugate_function_primal_apply,
        InnerProductSpace.toDualMap_apply_apply] using
        (fenchel_inequality g u (toDualMap ℝ E z) hg_proper)
    have hfenchel_z_real :
        inner ℝ z u ≤ (g u).toReal + ((conjugate_function_primal g z).toReal) := by
      rw [hu_val, hz_val, ← EReal.coe_add] at hfenchel_z
      exact EReal.coe_le_coe_iff.mp hfenchel_z
    have hx_sub_u_real :
        ((conjugate_function_primal g) (x - u)).toReal =
          inner ℝ (x - u) u - (g u).toReal := by
      exact congrArg EReal.toReal hdual_point_eq
    have hinner_sub :
        inner ℝ u (z - (x - u)) = inner ℝ z u - inner ℝ (x - u) u := by
      rw [inner_sub_right, real_inner_comm u z, real_inner_comm u (x - u)]
    have hsupport_real :
        inner ℝ u (z - (x - u)) ≤
          ((conjugate_function_primal g z).toReal) -
            ((conjugate_function_primal g) (x - u)).toReal := by
      nlinarith [hfenchel_z_real, hx_sub_u_real, hinner_sub]
    have hsupport_realE :
        ((inner ℝ u (z - (x - u)) : ℝ) : EReal) ≤
          (((((conjugate_function_primal g z).toReal -
              ((conjugate_function_primal g) (x - u)).toReal : ℝ)) : EReal)) :=
      EReal.coe_le_coe hsupport_real
    rw [hz_val, hx_sub_u_val]
    simpa [EReal.coe_sub, sub_sub_cancel] using hsupport_realE
  have hdual_singleton :
      prox[conjugate_function_primal g] x = {x - u} :=
    prox_eq_singleton_of_effective_domain_and_inner_support
      (conjugate_function_primal g) hg_dual_proper x (x - u)
      hx_sub_u_eff (by simpa [sub_sub_cancel] using hsupport_dual)
  simpa [g] using hdual_singleton

/-- Dividing the primal Fenchel conjugate by a positive scalar is reciprocal scaling. -/
public theorem conjugate_div_eq_inv_pos_smul
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) (μ : {r : ℝ // 0 < r}) :
    (fun y : E ↦ (conjugate_function_primal f) y / (μ : EReal)) =
      ((((1 / (μ : ℝ) : ℝ) : EReal) • (conjugate_function_primal f))) := by
  funext y
  change (conjugate_function_primal f) y / (μ : EReal) =
    (((1 / (μ : ℝ) : ℝ) : EReal) * (conjugate_function_primal f) y)
  rw [div_eq_mul_inv]
  have hrecip : (((1 / (μ : ℝ) : ℝ) : EReal)) = (μ : EReal)⁻¹ := by
    simpa [one_div] using (EReal.coe_inv (μ : ℝ))
  rw [mul_comm, ← hrecip]

/-- The conjugate proximal point at the reciprocal-scaled base point is the scaled primal
residual. -/
public theorem dual_moreau_prox_eq_singleton
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (μ : {r : ℝ // 0 < r}) (x u : E)
    (hprox : prox[((μ : EReal) • f)] x = {u}) :
    prox[((((1 / (μ : ℝ) : ℝ) : EReal) • (conjugate_function_primal f)))]
        ((μ : ℝ)⁻¹ • x) = {((μ : ℝ)⁻¹ • (x - u))} := by
  have hdual_singleton :
      prox[conjugate_function_primal ((μ : EReal) • f)] x = {x - u} :=
    prox_scaled_function_conjugate_eq_singleton_residual
      f hf_proper hf_closed hf_convex μ x u hprox
  have htransport :
      (μ : ℝ) • prox[fun y ↦ (conjugate_function_primal f) y / (μ : EReal)]
        ((μ : ℝ)⁻¹ • x) = {x - u} := by
    calc
      (μ : ℝ) • prox[fun y ↦ (conjugate_function_primal f) y / (μ : EReal)]
        ((μ : ℝ)⁻¹ • x)
          = prox[conjugate_function_primal ((μ : EReal) • f)] x := by
            symm
            rw [conjugate_function_primal_pos_real_mul f (μ : ℝ) μ.2]
            simpa [smul_eq_mul] using
              proximal_mapping_smul_precompose_inv_smul
                (g := conjugate_function_primal f) (lam := (μ : ℝ))
                (ne_of_gt μ.2) x
      _ = {x - u} := hdual_singleton
  have hdescaled :
      prox[fun y ↦ (conjugate_function_primal f) y / (μ : EReal)]
          ((μ : ℝ)⁻¹ • x) = {((μ : ℝ)⁻¹ • (x - u))} := by
    ext z
    have hμ : (μ : ℝ) ≠ 0 := ne_of_gt μ.2
    have hsmul :
        (μ : ℝ) • z ∈ (μ : ℝ) •
            prox[fun y ↦ (conjugate_function_primal f) y / (μ : EReal)]
              ((μ : ℝ)⁻¹ • x) ↔
          z ∈ prox[fun y ↦ (conjugate_function_primal f) y / (μ : EReal)]
            ((μ : ℝ)⁻¹ • x) := by
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ (a := (μ : ℝ))
        (A := prox[fun y ↦ (conjugate_function_primal f) y / (μ : EReal)]
          ((μ : ℝ)⁻¹ • x)) (x := (μ : ℝ) • z) (ha := hμ)]
      simpa [smul_smul, inv_mul_cancel₀ hμ]
    calc
      z ∈ prox[fun y ↦ (conjugate_function_primal f) y / (μ : EReal)]
          ((μ : ℝ)⁻¹ • x) ↔
        (μ : ℝ) • z ∈ (μ : ℝ) •
          prox[fun y ↦ (conjugate_function_primal f) y / (μ : EReal)]
            ((μ : ℝ)⁻¹ • x) := by
              simpa using hsmul.symm
      _ ↔ (μ : ℝ) • z ∈ {x - u} := by rw [htransport]
      _ ↔ z ∈ {((μ : ℝ)⁻¹ • (x - u))} := by
            simp only [Set.mem_singleton_iff]
            constructor
            · intro hz
              rw [← hz]
              simpa [smul_smul, inv_mul_cancel₀ hμ]
            · intro hz
              rw [hz]
              simpa [smul_smul, mul_inv_cancel₀ hμ]
  simpa [conjugate_div_eq_inv_pos_smul] using hdescaled

/-- The proximal mappings of a positively scaled proper closed convex function and its conjugate
satisfy the set-valued Moreau decomposition. -/
public theorem prox_scaled_conjugate_sum_eq_singleton
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (lam : {r : ℝ // 0 < r}) (x : E) :
    prox[((lam : EReal) • f)] x +
      (lam : ℝ) •
        prox[fun y ↦ (conjugate_function_primal f) y / (lam : EReal)]
          ((lam : ℝ)⁻¹ • x) = {x} := by
  rcases scaled_function_proper_closed_convex_of_pos f hf_proper hf_closed hf_convex lam with
    ⟨hscaled_proper, hscaled_closed, hscaled_convex⟩
  rcases prox_eq_singleton_of_proper_closed_convex (((lam : EReal) • f))
      hscaled_proper hscaled_closed hscaled_convex x with ⟨u, hu⟩
  have hdual_singleton :
      prox[conjugate_function_primal ((lam : EReal) • f)] x = {x - u} :=
    prox_scaled_function_conjugate_eq_singleton_residual
      f hf_proper hf_closed hf_convex lam x u hu
  have hdual_transport :
      (lam : ℝ) •
          prox[fun y ↦ (conjugate_function_primal f) y / (lam : EReal)]
            ((lam : ℝ)⁻¹ • x) = {x - u} := by
    calc
      (lam : ℝ) •
          prox[fun y ↦ (conjugate_function_primal f) y / (lam : EReal)]
            ((lam : ℝ)⁻¹ • x)
          = prox[conjugate_function_primal ((lam : EReal) • f)] x := by
            symm
            rw [conjugate_function_primal_pos_real_mul f (lam : ℝ) lam.2]
            simpa [smul_eq_mul] using
              proximal_mapping_smul_precompose_inv_smul
                (conjugate_function_primal f) (lam : ℝ) (ne_of_gt lam.2) x
      _ = {x - u} := hdual_singleton
  calc
    prox[((lam : EReal) • f)] x +
        (lam : ℝ) •
          prox[fun y ↦ (conjugate_function_primal f) y / (lam : EReal)]
            ((lam : ℝ)⁻¹ • x)
        = {u} + {x - u} := by rw [hu, hdual_transport]
    _ = {x} := by
      ext z
      simp [sub_eq_add_neg, add_left_comm]

/-- On a proper real inner product space, the pointwise sum of the proximal sets of a proper
lower semicontinuous convex function and its primal Fenchel conjugate at `x` is `{x}`. -/
public theorem prox_conjugate_sum_eq_singleton
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) (x : E) :
    prox[f] x + prox[conjugate_function_primal f] x = {x} := by
  simpa using
    prox_scaled_conjugate_sum_eq_singleton
      f hf_proper hf_closed hf_convex (⟨1, by
        change (0 : ℝ) < 1
        exact zero_lt_one⟩ : Set.Ioi (0 : ℝ)) x

section
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The transported dual quadratic penalty at the residual point equals the scaled norm-square of `u`. -/
public lemma dual_quadratic_term_eq_scaled_norm
    (μ : PosReal) (x u : E) :
    ((((1 / (2 * ((1 / μ : PosReal) : ℝ)) : ℝ) *
        ‖((μ : ℝ)⁻¹ • x) - ((μ : ℝ)⁻¹ • (x - u) )‖ ^ (2 : ℕ)) : ℝ) : EReal) =
      ((((1 / (2 * (μ : ℝ)) : ℝ) * ‖u‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
  have hμ : (μ : ℝ) ≠ 0 := ne_of_gt μ.2
  have hdiff :
      ((μ : ℝ)⁻¹ • x) - ((μ : ℝ)⁻¹ • (x - u)) = (μ : ℝ)⁻¹ • u := by
    -- The dual residual difference is the scaled primal point `u`.
    rw [smul_sub]
    abel
  have hreal :
      (1 / (2 * ((1 / μ : PosReal) : ℝ)) : ℝ) *
          ‖((μ : ℝ)⁻¹ • x) - ((μ : ℝ)⁻¹ • (x - u))‖ ^ (2 : ℕ) =
        (1 / (2 * (μ : ℝ)) : ℝ) * ‖u‖ ^ (2 : ℕ) := by
    -- After rewriting the norm of a scalar multiple, the coefficient simplifies by field algebra.
    rw [hdiff, norm_smul]
    have hinv_pos : 0 < (μ : ℝ)⁻¹ := by
      exact inv_pos.mpr μ.2
    rw [Real.norm_of_nonneg (le_of_lt hinv_pos)]
    rw [show ((1 / μ : PosReal) : ℝ) = (μ : ℝ)⁻¹ by simp [one_div]]
    field_simp [hμ]
  exact congrArg (fun r : ℝ ↦ ((r : ℝ) : EReal)) hreal


/-- The Moreau envelope of a proper closed convex function and its conjugate decompose into the
quadratic kernel at reciprocal scales. -/
public theorem moreau_envelope_decomposition
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (μ : PosReal) (x : E) :
    M[μ, f] x + M[1 / μ, conjugate_function_primal f] ((μ : ℝ)⁻¹ • x) = ω(μ) x := by
  rcases scaled_function_proper_closed_convex_of_pos f hf_proper hf_closed hf_convex μ with
    ⟨hscaled_proper, hscaled_closed, hscaled_convex⟩
  rcases prox_eq_singleton_of_proper_closed_convex (((μ : EReal) • f))
      hscaled_proper hscaled_closed hscaled_convex x with ⟨u, hprox⟩
  let q1 : ℝ := (1 / (2 * (μ : ℝ)) : ℝ) * ‖x - u‖ ^ (2 : ℕ)
  let q2 : ℝ := (1 / (2 * ((1 / μ : PosReal) : ℝ)) : ℝ) *
      ‖((μ : ℝ)⁻¹ • x) - ((μ : ℝ)⁻¹ • (x - u))‖ ^ (2 : ℕ)
  have hprimal : M[μ, f] x = f u + ((q1 : ℝ) : EReal) := by
    -- Evaluate the primal Moreau envelope at its unique proximal point.
    simpa [q1] using
      moreau_envelope_eq_of_scaled_prox_eq_singleton (f := f) (μ := μ) (x := x) (u := u) hprox
  have hdual_prox :
      prox[((((1 / μ : PosReal) : EReal) • (conjugate_function_primal f)))] ((μ : ℝ)⁻¹ • x) =
        {((μ : ℝ)⁻¹ • (x - u))} :=
    dual_moreau_prox_eq_singleton f hf_proper hf_closed hf_convex μ x u hprox
  have hdual :
      M[1 / μ, conjugate_function_primal f] ((μ : ℝ)⁻¹ • x) =
        (conjugate_function_primal f) ((μ : ℝ)⁻¹ • (x - u)) + ((q2 : ℝ) : EReal) := by
    -- Evaluate the dual Moreau envelope at the transported residual singleton.
    simpa [q2] using
      moreau_envelope_eq_of_scaled_prox_eq_singleton (f := conjugate_function_primal f) (μ := 1 / μ)
        (x := (μ : ℝ)⁻¹ • x) (u := (μ : ℝ)⁻¹ • (x - u)) hdual_prox
  have hfenchel :
      f u + (conjugate_function_primal f) ((μ : ℝ)⁻¹ • (x - u)) =
        ((inner ℝ u ((μ : ℝ)⁻¹ • (x - u)) : ℝ) : EReal) :=
    fenchel_young_eq_of_scaled_prox_singleton f hf_proper hf_closed hf_convex μ x u hprox
  have hq2 :
      ((q2 : ℝ) : EReal) = (((1 / (2 * (μ : ℝ)) : ℝ) * ‖u‖ ^ (2 : ℕ) : ℝ) : EReal) := by
    -- The transported dual quadratic penalty is the scaled norm-square of `u`.
    simpa [q2] using dual_quadratic_term_eq_scaled_norm (E := E) μ x u
  have hreal :
      inner ℝ u ((μ : ℝ)⁻¹ • (x - u)) + q1 + (1 / (2 * (μ : ℝ)) : ℝ) * ‖u‖ ^ (2 : ℕ) =
        (1 / (2 * (μ : ℝ)) : ℝ) * ‖x‖ ^ (2 : ℕ) := by
    have hμ : (μ : ℝ) ≠ 0 := ne_of_gt μ.2
    have hnorm :
        ‖x‖ ^ (2 : ℕ) = ‖x - u‖ ^ (2 : ℕ) + 2 * inner ℝ (x - u) u + ‖u‖ ^ (2 : ℕ) := by
      -- Rewrite `x` as residual plus proximal point, then expand the squared norm.
      calc
        ‖x‖ ^ (2 : ℕ) = ‖(x - u) + u‖ ^ (2 : ℕ) := by
          congr 1
          abel
        _ = ‖x - u‖ ^ (2 : ℕ) + 2 * inner ℝ (x - u) u + ‖u‖ ^ (2 : ℕ) := by
              rw [norm_add_sq_real]
    have hinner :
        inner ℝ u ((μ : ℝ)⁻¹ • (x - u)) = (μ : ℝ)⁻¹ * inner ℝ (x - u) u := by
      rw [real_inner_smul_right, real_inner_comm]
    have hscaled := congrArg (fun t : ℝ ↦ (1 / (2 * (μ : ℝ)) : ℝ) * t) hnorm
    -- Scale the norm expansion by `1 / (2μ)` and match the cross term with the inner product.
    rw [hinner]
    simp [q1]
    have hscaled' :
        (1 / (2 * (μ : ℝ)) : ℝ) * ‖x‖ ^ (2 : ℕ) =
          (1 / (2 * (μ : ℝ)) : ℝ) * ‖x - u‖ ^ (2 : ℕ) +
            (1 / (2 * (μ : ℝ)) : ℝ) * (2 * inner ℝ (x - u) u) +
            (1 / (2 * (μ : ℝ)) : ℝ) * ‖u‖ ^ (2 : ℕ) := by
      simpa [mul_add, add_mul, add_assoc] using hscaled
    have hcross :
        (μ : ℝ)⁻¹ * inner ℝ (x - u) u =
          (1 / (2 * (μ : ℝ)) : ℝ) * (2 * inner ℝ (x - u) u) := by
      field_simp [hμ]
    rw [hcross]
    simpa [add_assoc, add_left_comm, add_comm] using hscaled'.symm
  -- Substitute the two envelope evaluations, apply Fenchel--Young, and fold the remaining
  -- finite real expression back into the owner quadratic term `ω(μ) x`.
  calc
    M[μ, f] x + M[1 / μ, conjugate_function_primal f] ((μ : ℝ)⁻¹ • x)
        = (f u + ((q1 : ℝ) : EReal)) +
            ((conjugate_function_primal f) ((μ : ℝ)⁻¹ • (x - u)) + ((q2 : ℝ) : EReal)) := by
              rw [hprimal, hdual]
    _ = (f u + (conjugate_function_primal f) ((μ : ℝ)⁻¹ • (x - u))) + (((q1 : ℝ) : EReal) + ((q2 : ℝ) : EReal)) := by
          simp [add_assoc, add_left_comm, add_comm]
    _ = ((inner ℝ u ((μ : ℝ)⁻¹ • (x - u)) : ℝ) : EReal) +
          (((q1 : ℝ) : EReal) + ((q2 : ℝ) : EReal)) := by
            rw [hfenchel]
    _ = ((inner ℝ u ((μ : ℝ)⁻¹ • (x - u)) : ℝ) : EReal) +
          (((q1 + (1 / (2 * (μ : ℝ)) : ℝ) * ‖u‖ ^ (2 : ℕ) : ℝ) : EReal)) := by
            rw [hq2, ← EReal.coe_add]
    _ = (((inner ℝ u ((μ : ℝ)⁻¹ • (x - u)) + q1 +
          (1 / (2 * (μ : ℝ)) : ℝ) * ‖u‖ ^ (2 : ℕ) : ℝ) : ℝ) : EReal) := by
            rw [← EReal.coe_add]
            congr 1
            ring
    _ = (((1 / (2 * (μ : ℝ)) : ℝ) * ‖x‖ ^ (2 : ℕ) : ℝ) : EReal) := by
          exact congrArg (fun r : ℝ ↦ ((r : ℝ) : EReal)) hreal
    _ = ω(μ) x := by
          rw [moreau_quadratic_kernel_apply]

end

end

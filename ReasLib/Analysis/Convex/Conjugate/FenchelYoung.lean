/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Subdifferential
public import ReasLib.Analysis.Convex.Conjugate
public import ReasLib.Analysis.Convex.ProperFunction
public import ReasLib.Analysis.Convex.SubdifferentialExistence
public import ReasLib.Analysis.Convex.Conjugate.FenchelMoreau
public import ReasLib.Data.EReal.Operations
public import ReasLib.Analysis.Convex.FunctionScaling
public import ReasLib.Optimization.Proximal.Defs
public import ReasLib.Optimization.Proximal.Optimality
public import ReasLib.Analysis.Convex.StrongDualSubdifferential
public import ReasLib.Analysis.Convex.EuclideanSubdifferential

/-!
# Fenchel–Young equality and subdifferentials

Fenchel–Young equality for a proper function holds precisely when the dual
vector is a subgradient at the primal point, or equivalently when the primal
point attains the supremum defining the conjugate. For lower semicontinuous
convex functions, biconjugation gives the corresponding dual maximization
criterion and the subgradient relation in the bidual. The module also gives
minimizer identities at zero and obtains equality from a scaled proximal
optimality condition.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 23.
-/

@[expose] public section

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- A subgradient at `x` bounds every term in the defining supremum of the Fenchel conjugate. -/
public lemma conjugateObjective_le_pairingSub_of_memSubdifferential
    (f : E → EReal) (hf_ne_bot : ∀ z, f z ≠ ⊥) {x : E} {y : Module.Dual ℝ E}
    (hy : y ∈ ∂f(x)) (z : E) :
    ((y z : EReal) - f z) ≤ (y x : EReal) - f x := by
  rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain] at hy
  rcases hy with ⟨hx, hy⟩
  by_cases hz : z ∈ effective_domain f
  · have hfx_top : f x ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hx)
    have hfz_top : f z ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hz)
    lift f x to ℝ using ⟨hfx_top, hf_ne_bot x⟩ with fx hfx
    lift f z to ℝ using ⟨hfz_top, hf_ne_bot z⟩ with fz hfz
    have hy_real : fx + y (z - x) ≤ fz := by
      have hy_ereal : (((fx + y (z - x) : ℝ) : EReal) ≤ (fz : EReal)) := by
        simpa [← hfx, ← hfz, ge_iff_le, EReal.coe_add] using hy z hz
      exact EReal.coe_le_coe_iff.mp hy_ereal
    have hpair_real : y z - fz ≤ y x - fx := by
      have hy_real' : fx + (y z - y x) ≤ fz := by
        simpa [map_sub, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hy_real
      linarith
    have hpair_ereal :
        (((y z - fz : ℝ) : EReal) ≤ ((y x - fx : ℝ) : EReal)) :=
      EReal.coe_le_coe hpair_real
    simpa [hfx, hfz, EReal.coe_sub] using hpair_ereal
  · have hfz_top : f z = ⊤ := by
      exact le_antisymm le_top (not_lt.mp (by simpa [mem_effective_domain] using hz))
    simp [hfz_top]

/-- A conjugate upper bound by the pairing difference at `x` implies subdifferential membership. -/
public lemma mem_subdifferential_of_conjugate_le_pairingSub
    (f : E → EReal) (hf_ne_bot : ∀ z, f z ≠ ⊥) {x : E} {y : Module.Dual ℝ E}
    (hx : x ∈ effective_domain f) (hle : conjugate_function f y ≤ (y x : EReal) - f x) :
    y ∈ ∂ f(x) := by
  rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain]
  refine ⟨hx, ?_⟩
  intro z hz
  have hz_term : ((y z : EReal) - f z) ≤ conjugate_function f y := by
    rw [conjugate_function_apply]
    exact le_sSup (Set.mem_range_self z)
  have hpair : ((y z : EReal) - f z) ≤ (y x : EReal) - f x := hz_term.trans hle
  have hfx_top : f x ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hx)
  have hfz_top : f z ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hz)
  lift f x to ℝ using ⟨hfx_top, hf_ne_bot x⟩ with fx hfx
  lift f z to ℝ using ⟨hfz_top, hf_ne_bot z⟩ with fz hfz
  have hpair_real : y z - fz ≤ y x - fx := by
    have hpair_ereal : (((y z - fz : ℝ) : EReal) ≤ ((y x - fx : ℝ) : EReal)) := by
      simpa [hfx, hfz, EReal.coe_sub] using hpair
    exact EReal.coe_le_coe_iff.mp hpair_ereal
  have hsubgrad_real : fx + y (z - x) ≤ fz := by
    have hsubgrad_real' : fx + (y z - y x) ≤ fz := by
      linarith
    simpa [map_sub, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsubgrad_real'
  have hsubgrad_ereal : (((fx + y (z - x) : ℝ) : EReal) ≤ (fz : EReal)) :=
    EReal.coe_le_coe hsubgrad_real
  simpa [ge_iff_le, hfx, hfz, EReal.coe_add] using hsubgrad_ereal

/-- If `f` never takes `⊥`, Fenchel–Young equality is equivalent to subdifferential membership. -/
public theorem pairing_eq_add_conjugate_iff_mem_subdifferential
    (f : E → EReal) (hf_ne_bot : ∀ z, f z ≠ ⊥) (x : E) (y : Module.Dual ℝ E) :
    (y x : EReal) = f x + conjugate_function f y ↔ y ∈ ∂ f(x) := by
  constructor
  · intro hEq
    have hx : x ∈ effective_domain f := by
      by_contra hx
      have hfx_top : f x = ⊤ := by
        exact le_antisymm le_top (not_lt.mp (by simpa [mem_effective_domain] using hx))
      by_cases hconj_bot : conjugate_function f y = ⊥
      · have hyx_bot : (y x : EReal) = ⊥ := by
          calc
            (y x : EReal) = f x + conjugate_function f y := hEq
            _ = ⊥ := by simp [hfx_top, hconj_bot]
        exact EReal.coe_ne_bot (y x) hyx_bot
      · have hyx_top : (y x : EReal) = ⊤ := by
          calc
            (y x : EReal) = f x + conjugate_function f y := hEq
            _ = ⊤ := by simp [hfx_top, hconj_bot]
        exact EReal.coe_ne_top (y x) hyx_top
    have hfx_top : f x ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hx)
    have hsum : conjugate_function f y + f x ≤ (y x : EReal) := by
      simpa [add_comm] using hEq.ge
    have hle : conjugate_function f y ≤ (y x : EReal) - f x := by
      exact (EReal.le_sub_iff_add_le (.inl (hf_ne_bot x)) (.inl hfx_top)).2 hsum
    exact mem_subdifferential_of_conjugate_le_pairingSub f hf_ne_bot hx hle
  · intro hy
    have hx : x ∈ effective_domain f := by
      rw [mem_subdifferential] at hy
      exact hy.1
    have hobj :
        conjugate_function f y ≤ (y x : EReal) - f x := by
      rw [conjugate_function_apply]
      refine sSup_le ?_
      rintro _ ⟨z, rfl⟩
      exact conjugateObjective_le_pairingSub_of_memSubdifferential f hf_ne_bot hy z
    have hterm : ((y x : EReal) - f x) ≤ conjugate_function f y := by
      rw [conjugate_function_apply]
      exact le_sSup (Set.mem_range_self x)
    have hterm_ne_bot : ((y x : EReal) - f x) ≠ ⊥ := by
      have hfx_top : f x ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hx)
      lift f x to ℝ using ⟨hfx_top, hf_ne_bot x⟩ with fx hfx
      simpa [← hfx, EReal.coe_sub] using EReal.coe_ne_bot (y x - fx)
    have hconj_ne_bot : conjugate_function f y ≠ ⊥ := by
      exact bot_lt_iff_ne_bot.mp
        ((bot_lt_iff_ne_bot.mpr hterm_ne_bot).trans_le hterm)
    have hlower : (y x : EReal) ≤ f x + conjugate_function f y := by
      have hlower' : (y x : EReal) ≤ conjugate_function f y + f x := by
        exact (EReal.sub_le_iff_le_add (.inl (hf_ne_bot x)) (.inr hconj_ne_bot)).1 hterm
      simpa [add_comm] using hlower'
    have hupper : f x + conjugate_function f y ≤ (y x : EReal) := by
      have hupper' : conjugate_function f y + f x ≤ (y x : EReal) :=
        EReal.add_le_of_le_sub hobj
      simpa [add_comm] using hupper'
    exact le_antisymm hlower hupper

/-- For a proper function, Fenchel–Young equality is equivalent to subdifferential membership. -/
public theorem pairing_eq_add_conjugate_iff_mem_subdifferential_of_proper
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f) (x : E)
    (y : Module.Dual ℝ E) :
    (y x : EReal) = f x + conjugate_function f y ↔ y ∈ ∂ f(x) := by
  simpa using pairing_eq_add_conjugate_iff_mem_subdifferential f hf_proper.ne_bot x y

end

open InnerProductSpace (toDualMap)
section
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A scaled proximal singleton yields Fenchel--Young equality at the primal point and its
reciprocal residual dual point. -/
lemma fenchel_young_eq_of_scaled_prox_singleton
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (μ : PosReal) (x u : E)
    (hprox : prox[((μ : EReal) • f)] x = {u}) :
    f u + (conjugate_function_primal f) ((μ : ℝ)⁻¹ • (x - u)) =
      ((inner ℝ u ((μ : ℝ)⁻¹ • (x - u)) : ℝ) : EReal) := by
  rcases scaled_function_proper_closed_convex_of_pos f hf_proper hf_closed hf_convex μ with
    ⟨hscaled_proper, _, hscaled_convex⟩
  have hsub :
      toDualMap ℝ E (x - u) ∈ strongDualSubdifferential (((μ : EReal) • f)) u := by
    -- The primal proximal singleton gives the residual subgradient for the scaled problem.
    exact
      (prox_eq_singleton_iff_toDualMap_sub_mem_strongDualSubdifferential
        (((μ : EReal) • f)) hscaled_proper hscaled_convex x u).mp hprox
  have hsupport_scaled :=
      (toDualMap_sub_mem_strongDualSubdifferential_iff_forall_inner_le
        (((μ : EReal) • f)) hscaled_proper x u).1 hsub
  have hu_scaled_eff : u ∈ effective_domain (((μ : EReal) • f)) := hsupport_scaled.1
  have hu_top : f u ≠ ⊤ := by
    -- Finite scaled value at `u` forces the original value `f u` to be finite.
    intro hfu_top
    rw [mem_effective_domain] at hu_scaled_eff
    rw [Pi.smul_apply, smul_eq_mul, hfu_top, EReal.mul_top_of_pos (by exact_mod_cast μ.2)] at hu_scaled_eff
    exact not_lt_of_ge le_top hu_scaled_eff
  have hu_eff : u ∈ effective_domain f :=
    mem_effective_domain.mpr (lt_top_iff_ne_top.mpr hu_top)
  let fu : ℝ := (f u).toReal
  have hu_val : f u = ((fu : ℝ) : EReal) := by
    exact (EReal.coe_toReal (mem_effective_domain.mp hu_eff).ne (hf_proper.ne_bot u)).symm
  have hmem :
      ((toDualMap ℝ E ((μ : ℝ)⁻¹ • (x - u)) : StrongDual ℝ E) : Module.Dual ℝ E) ∈
        subdifferential f u := by
    -- Descale the supporting inequality directly on the subdifferential owner predicate.
    rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain]
    refine ⟨hu_eff, ?_⟩
    intro y hy
    let fy : ℝ := (f y).toReal
    have hy_val : f y = ((fy : ℝ) : EReal) := by
      exact (EReal.coe_toReal (mem_effective_domain.mp hy).ne (hf_proper.ne_bot y)).symm
    have hy_scaled : y ∈ effective_domain (((μ : EReal) • f)) := by
      rw [mem_effective_domain]
      calc
        (((μ : EReal) • f) y) = (((μ : EReal) * ((fy : ℝ) : EReal)) : EReal) := by
          rw [Pi.smul_apply, smul_eq_mul, hy_val]
        _ = ((((μ : ℝ) * fy : ℝ)) : EReal) := by
              rw [← EReal.coe_mul]
        _ < ⊤ := EReal.coe_lt_top _
    have hineq_scaled := hsupport_scaled.2 y hy_scaled
    have hy_scaled_val : (((μ : EReal) • f) y) = ((((μ : ℝ) * fy : ℝ)) : EReal) := by
      calc
        (((μ : EReal) • f) y) = (((μ : EReal) * ((fy : ℝ) : EReal)) : EReal) := by
          rw [Pi.smul_apply, smul_eq_mul, hy_val]
        _ = ((((μ : ℝ) * fy : ℝ)) : EReal) := by
              rw [← EReal.coe_mul]
    have hu_scaled_val : (((μ : EReal) • f) u) = ((((μ : ℝ) * fu : ℝ)) : EReal) := by
      calc
        (((μ : EReal) • f) u) = (((μ : EReal) * ((fu : ℝ) : EReal)) : EReal) := by
          rw [Pi.smul_apply, smul_eq_mul, hu_val]
        _ = ((((μ : ℝ) * fu : ℝ)) : EReal) := by
              rw [← EReal.coe_mul]
    have hineq_scaled' :
        ((inner ℝ (x - u) (y - u) : ℝ) : EReal) ≤
          ((((μ : ℝ) * fy - (μ : ℝ) * fu : ℝ)) : EReal) := by
      calc
        ((inner ℝ (x - u) (y - u) : ℝ) : EReal)
            ≤ (((μ : EReal) • f) y) - (((μ : EReal) • f) u) := hineq_scaled
        _ = ((((μ : ℝ) * fy : ℝ)) : EReal) - ((((μ : ℝ) * fu : ℝ)) : EReal) := by
              rw [hy_scaled_val, hu_scaled_val]
        _ = ((((μ : ℝ) * fy - (μ : ℝ) * fu : ℝ)) : EReal) := by
              rw [EReal.coe_sub]
    have hineq_real : inner ℝ (x - u) (y - u) ≤ (μ : ℝ) * fy - (μ : ℝ) * fu := by
      exact EReal.coe_le_coe_iff.mp hineq_scaled'
    have hineq_real' : fu + (μ : ℝ)⁻¹ * inner ℝ (x - u) (y - u) ≤ fy := by
      have hμpos : 0 < (μ : ℝ) := μ.2
      have hμ : (μ : ℝ) ≠ 0 := ne_of_gt hμpos
      have hstep : inner ℝ (x - u) (y - u) + (μ : ℝ) * fu ≤ (μ : ℝ) * fy := by
        nlinarith [hineq_real]
      have hmul :
          (μ : ℝ) * (fu + (μ : ℝ)⁻¹ * inner ℝ (x - u) (y - u)) ≤ (μ : ℝ) * fy := by
        calc
          (μ : ℝ) * (fu + (μ : ℝ)⁻¹ * inner ℝ (x - u) (y - u))
              = (μ : ℝ) * fu + inner ℝ (x - u) (y - u) := by
                  field_simp [hμ]
          _ = inner ℝ (x - u) (y - u) + (μ : ℝ) * fu := by
                ring
          _ ≤ (μ : ℝ) * fy := hstep
      exact le_of_mul_le_mul_left hmul hμpos
    rw [hy_val, hu_val]
    change ((fy : ℝ) : EReal) ≥ ((fu : ℝ) : EReal) +
      (((inner ℝ ((μ : ℝ)⁻¹ • (x - u)) (y - u) : ℝ)) : EReal)
    rw [real_inner_smul_left, ← EReal.coe_add]
    exact_mod_cast hineq_real'
  have hfenchel :
      (((toDualMap ℝ E ((μ : ℝ)⁻¹ • (x - u)) : StrongDual ℝ E) : Module.Dual ℝ E) u : EReal) =
        f u + conjugate_function f
          (((toDualMap ℝ E ((μ : ℝ)⁻¹ • (x - u)) : StrongDual ℝ E) : Module.Dual ℝ E)) := by
    -- Apply the Fenchel--Young equality criterion at the unscaled primal/dual pair.
    exact
      (pairing_eq_add_conjugate_iff_mem_subdifferential
        f hf_proper.ne_bot u
        (((toDualMap ℝ E ((μ : ℝ)⁻¹ • (x - u)) : StrongDual ℝ E) : Module.Dual ℝ E))).2 hmem
  have hinner_sub : inner ℝ u (x - u) = inner ℝ x u - ‖u‖ ^ (2 : ℕ) := by
    -- Expand the residual pairing into the textbook `⟪x, u⟫ - ‖u‖²` form.
    calc
      inner ℝ u (x - u) = inner ℝ u x - inner ℝ u u := by
        rw [inner_sub_right]
      _ = inner ℝ x u - ‖u‖ ^ (2 : ℕ) := by
            rw [real_inner_comm, real_inner_self_eq_norm_sq]
  have hinner :
      inner ℝ u ((μ : ℝ)⁻¹ • (x - u)) = (μ : ℝ)⁻¹ * (inner ℝ x u - ‖u‖ ^ (2 : ℕ)) := by
    rw [real_inner_smul_right, hinner_sub]
  simpa [conjugate_function_primal_apply, InnerProductSpace.toDualMap_apply_apply, hinner] using
    hfenchel.symm


end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For proper, lower semicontinuous, convex `f`, the primal subtraction equality is equivalent
to the corresponding biconjugate subtraction equality. -/
public lemma primalSub_eq_biconjugateSub_iff_of_proper_closedConvex
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (x : E) (y : Module.Dual ℝ E) :
    f x = (y x : EReal) - conjugate_function f y ↔
      conjugate_function (conjugate_function f) (Module.Dual.eval ℝ E x) =
        (y x : EReal) - conjugate_function f y := by
  have hbiconj : biconjugate_function f x = f x := by
    simpa [biconjugate_function] using
      congrArg (fun g : E → EReal ↦ g x)
        (biconjugate_function_eq_self_of_proper_closed_convex
          f hf_proper hf_closed hf_convex)
  have hdual :
      conjugate_function (conjugate_function f) (Module.Dual.eval ℝ E x) =
          (y x : EReal) - conjugate_function f y ↔
        IsMaxOn
          (fun y' : Module.Dual ℝ E ↦ (y' x : EReal) - conjugate_function f y')
          Set.univ y := by
    change biconjugate_function f x = (y x : EReal) - conjugate_function f y ↔ _
    rw [biconjugate_function_apply, isMaxOn_univ_iff]
    constructor
    · intro hEq y'
      have hy' :
          ((y' x : EReal) - conjugate_function f y') ≤
            sSup (Set.range fun z : Module.Dual ℝ E ↦
              (z x : EReal) - conjugate_function f z) :=
        le_sSup (Set.mem_range_self y')
      simpa [hEq] using hy'
    · intro hmax
      apply le_antisymm
      · refine sSup_le ?_
        rintro _ ⟨y', rfl⟩
        exact hmax y'
      · exact le_sSup (Set.mem_range_self y)
  have hprimal :
      f x = (y x : EReal) - conjugate_function f y ↔
        IsMaxOn
          (fun y' : Module.Dual ℝ E ↦ (y' x : EReal) - conjugate_function f y')
          Set.univ y := by
    rw [← hbiconj]
    exact hdual
  exact hprimal.trans hdual.symm

/-- A dual vector belongs to the subdifferential at `x` exactly when it maximizes the
Fenchel affine objective on the whole algebraic dual. -/
public theorem mem_subdifferential_iff_isMaxOn_affine_minus_conjugate
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (x : E) (y : Module.Dual ℝ E) :
    y ∈ ∂ f(x) ↔
      IsMaxOn (fun y' : Module.Dual ℝ E ↦ (y' x : EReal) - conjugate_function f y')
        Set.univ y := by
  have hyx_ne_top : (y x : EReal) ≠ ⊤ := EReal.coe_ne_top (y x)
  have hconj_ne_bot : conjugate_function f y ≠ ⊥ :=
    conjugateFunctionNeBot_ofProper f hf_proper y
  have hpair :
      y ∈ ∂ f(x) ↔ (y x : EReal) = f x + conjugate_function f y :=
    (pairing_eq_add_conjugate_iff_mem_subdifferential_of_proper f hf_proper x y).symm
  have hsub :
      (y x : EReal) = f x + conjugate_function f y ↔
        f x = (y x : EReal) - conjugate_function f y :=
    eq_add_iff_left_eq_sub_of_ne_bot (hf_proper.ne_bot x) hconj_ne_bot hyx_ne_top
  have hmax :
      conjugate_function (conjugate_function f) (Module.Dual.eval ℝ E x) =
          (y x : EReal) - conjugate_function f y ↔
        IsMaxOn
          (fun y' : Module.Dual ℝ E ↦ (y' x : EReal) - conjugate_function f y')
          Set.univ y := by
    change biconjugate_function f x =
      (y x : EReal) - conjugate_function f y ↔ _
    rw [biconjugate_function_apply, isMaxOn_univ_iff]
    constructor
    · intro hEq y'
      have hy' :
          ((y' x : EReal) - conjugate_function f y') ≤
            sSup (Set.range fun z : Module.Dual ℝ E ↦
              (z x : EReal) - conjugate_function f z) :=
        le_sSup (Set.mem_range_self y')
      simpa [hEq] using hy'
    · intro hmax
      apply le_antisymm
      · refine sSup_le ?_
        rintro _ ⟨y', rfl⟩
        exact hmax y'
      · exact le_sSup (Set.mem_range_self y)
  exact hpair.trans <| hsub.trans <|
    (primalSub_eq_biconjugateSub_iff_of_proper_closedConvex
      f hf_proper hf_closed hf_convex x y).trans hmax

/-- Properness and convexity ensure that the biconjugate value at `x` is not `⊥`. -/
public lemma biconjugateValue_ne_bot_of_proper_convex
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f) (hf_convex : is_convex_function f)
    (x : E) :
    conjugate_function (conjugate_function f) (Module.Dual.eval ℝ E x) ≠ ⊥ := by
  rcases exists_subdifferentiable_point_in_effective_domain_of_proper_convex
      f hf_proper hf_convex with ⟨x₀, hx₀, hx₀_sub⟩
  rcases hx₀_sub with ⟨g, hg⟩
  have hpair : (g x₀ : EReal) = f x₀ + conjugate_function f g :=
    (pairing_eq_add_conjugate_iff_mem_subdifferential f hf_proper.ne_bot x₀ g).2 hg
  have hconj_ne_bot : conjugate_function f g ≠ ⊥ :=
    conjugateFunctionNeBot_ofProper f hf_proper g
  have hconj_eq : conjugate_function f g = (g x₀ : EReal) - f x₀ := by
    exact
      (eq_add_iff_left_eq_sub_of_ne_bot
        hconj_ne_bot (hf_proper.ne_bot x₀) (EReal.coe_ne_top (g x₀))).1 <| by
          simpa [add_comm] using hpair
  have hfx_top : f x₀ ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hx₀)
  lift f x₀ to ℝ using ⟨hfx_top, hf_proper.ne_bot x₀⟩ with fx hfx
  have hconj_eq' : conjugate_function f g = ((g x₀ - fx : ℝ) : EReal) := by
    simpa [hfx, EReal.coe_sub] using hconj_eq
  have hconj_lt_top : conjugate_function f g < ⊤ := by
    rw [hconj_eq']
    exact EReal.coe_lt_top (g x₀ - fx)
  lift conjugate_function f g to ℝ using
      ⟨lt_top_iff_ne_top.mp hconj_lt_top, hconj_ne_bot⟩ with cg hcg
  have hterm_ne_bot : ((g x : EReal) - conjugate_function f g) ≠ ⊥ := by
    rw [← hcg]
    simpa [EReal.coe_sub] using EReal.coe_ne_bot (g x - cg)
  have hterm_le :
      ((g x : EReal) - conjugate_function f g) ≤
        conjugate_function (conjugate_function f) (Module.Dual.eval ℝ E x) := by
    change ((g x : EReal) - conjugate_function f g) ≤ biconjugate_function f x
    rw [biconjugate_function_apply]
    exact le_sSup (Set.mem_range_self g)
  exact bot_lt_iff_ne_bot.mp
    ((bot_lt_iff_ne_bot.mpr hterm_ne_bot).trans_le hterm_le)

/-- Under properness, closedness, and convexity, primal Fenchel–Young equality is equivalent to
the corresponding equality for the conjugate and biconjugate. -/
public lemma primalPairingEq_iff_conjugatePairingEq_of_proper_closedConvex
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) (x : E)
    (y : Module.Dual ℝ E) :
    (y x : EReal) = f x + conjugate_function f y ↔
      (y x : EReal) = conjugate_function f y +
        conjugate_function (conjugate_function f) (Module.Dual.eval ℝ E x) := by
  have hyx_ne_top : (y x : EReal) ≠ ⊤ := EReal.coe_ne_top (y x)
  have hfy_ne_bot : conjugate_function f y ≠ ⊥ :=
    conjugateFunctionNeBot_ofProper f hf_proper y
  have hbiconj_ne_bot :
      conjugate_function (conjugate_function f) (Module.Dual.eval ℝ E x) ≠ ⊥ :=
    biconjugateValue_ne_bot_of_proper_convex f hf_proper hf_convex x
  have hprimal_add :
      (y x : EReal) = f x + conjugate_function f y ↔
        f x = (y x : EReal) - conjugate_function f y :=
    eq_add_iff_left_eq_sub_of_ne_bot (hf_proper.ne_bot x) hfy_ne_bot hyx_ne_top
  have hdual_add :
      (y x : EReal) = conjugate_function f y +
          conjugate_function (conjugate_function f) (Module.Dual.eval ℝ E x) ↔
        conjugate_function (conjugate_function f) (Module.Dual.eval ℝ E x) =
          (y x : EReal) - conjugate_function f y := by
    simpa [add_comm] using
      (eq_add_iff_left_eq_sub_of_ne_bot hbiconj_ne_bot hfy_ne_bot hyx_ne_top)
  exact hprimal_add.trans <| (primalSub_eq_biconjugateSub_iff_of_proper_closedConvex
    f hf_proper hf_closed hf_convex x y).trans hdual_add.symm

omit [FiniteDimensional ℝ E] in
/-- The conjugate-side Fenchel–Young equality is equivalent to evaluation membership in the
subdifferential of the conjugate. -/
public lemma conjugatePairingEq_iff_eval_mem_subdifferential
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f) (x : E)
    (y : Module.Dual ℝ E) :
    (y x : EReal) = conjugate_function f y +
      conjugate_function (conjugate_function f) (Module.Dual.eval ℝ E x) ↔
      Module.Dual.eval ℝ E x ∈ ∂ (conjugate_function f)(y) := by
  let g : Module.Dual ℝ E → EReal := conjugate_function f
  have hg_ne_bot : ∀ z : Module.Dual ℝ E, g z ≠ ⊥ := fun z ↦
    conjugateFunctionNeBot_ofProper f hf_proper z
  simpa [g, add_comm] using
    (pairing_eq_add_conjugate_iff_mem_subdifferential
      g hg_ne_bot y (Module.Dual.eval ℝ E x))

/-- Under properness, lower semicontinuity, and convexity, primal Fenchel–Young equality is
equivalent to evaluation membership in the subdifferential of the conjugate. -/
public theorem pairing_eq_add_conjugate_iff_eval_mem_subdifferential_conjugate
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) (x : E)
    (y : Module.Dual ℝ E) :
    (y x : EReal) = f x + conjugate_function f y ↔
      Module.Dual.eval ℝ E x ∈ ∂ (conjugate_function f)(y) := by
  exact
    (primalPairingEq_iff_conjugatePairingEq_of_proper_closedConvex
      f hf_proper hf_closed hf_convex x y).trans
      (conjugatePairingEq_iff_eval_mem_subdifferential f hf_proper x y)


section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- The conjugate value equals the affine-minus-function value at `x` exactly when
`x` maximizes that objective over the whole space. -/
public theorem conjugate_function_eq_iff_isMaxOn_pairing_sub_function
    (f : E → EReal) (x : E) (y : Module.Dual ℝ E) :
    conjugate_function f y = (y x : EReal) - f x ↔
      IsMaxOn (fun x' : E ↦ (y x' : EReal) - f x') Set.univ x := by
  rw [conjugate_function_apply, isMaxOn_univ_iff]
  constructor
  · intro hEq x'
    have hx' :
        ((y x' : EReal) - f x') ≤
          sSup (Set.range fun z : E ↦ (y z : EReal) - f z) :=
      le_sSup (Set.mem_range_self x')
    simpa [hEq] using hx'
  · intro hmax
    apply le_antisymm
    · refine sSup_le ?_
      rintro _ ⟨x', rfl⟩
      exact hmax x'
    · exact le_sSup (Set.mem_range_self x)

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For proper, lower-semicontinuous, convex `f`, the equality
`f x = ⟪y, x⟫ - f* y` holds exactly when `y` maximizes the dual affine-minus-conjugate
objective over the whole dual space. -/
public theorem self_eq_pairing_sub_conjugate_iff_isMaxOn_dual_of_proper_closed_convex
    (f : E → EReal) (hproper : IsProperExtendedRealFunction f)
    (hclosed : LowerSemicontinuous f) (hconvex : is_convex_function f)
    (x : E) (y : Module.Dual ℝ E) :
    f x = (y x : EReal) - conjugate_function f y ↔
      IsMaxOn
        (fun y' : Module.Dual ℝ E ↦ (y' x : EReal) - conjugate_function f y')
        Set.univ y := by
  have hdual :
      conjugate_function (conjugate_function f) (Module.Dual.eval ℝ E x) =
          ((Module.Dual.eval ℝ E x) y : EReal) - conjugate_function f y ↔
        IsMaxOn
          (fun y' : Module.Dual ℝ E ↦
            ((Module.Dual.eval ℝ E x) y' : EReal) - conjugate_function f y')
          Set.univ y := by
    simpa using
      (conjugate_function_eq_iff_isMaxOn_pairing_sub_function
        (f := conjugate_function f) (x := y) (y := Module.Dual.eval ℝ E x))
  have hbiconj :
      conjugate_function (conjugate_function f) (Module.Dual.eval ℝ E x) = f x := by
    simpa [biconjugate_function] using
      congrArg (fun g : E → EReal ↦ g x)
        (biconjugate_function_eq_self_of_proper_closed_convex
          f hproper hclosed hconvex)
  constructor
  · intro hEq
    have hEq' :
        conjugate_function (conjugate_function f) (Module.Dual.eval ℝ E x) =
          ((Module.Dual.eval ℝ E x) y : EReal) - conjugate_function f y := by
      simpa [hbiconj] using hEq
    simpa using hdual.mp hEq'
  · intro hmax
    have hmax' :
        IsMaxOn
          (fun y' : Module.Dual ℝ E ↦
            ((Module.Dual.eval ℝ E x) y' : EReal) - conjugate_function f y')
          Set.univ y := by
      simpa using hmax
    have hEq' :
        conjugate_function (conjugate_function f) (Module.Dual.eval ℝ E x) =
          ((Module.Dual.eval ℝ E x) y : EReal) - conjugate_function f y :=
      hdual.mpr hmax'
    simpa [hbiconj] using hEq'

end


section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On the whole space, a point maximizes the negation of an extended-real objective exactly when it minimizes the objective. -/
public lemma isMaxOn_univ_neg_iff_isMinOn_univ
    {X : Type*} (φ : X → EReal) (x : X) :
    IsMaxOn (fun z ↦ -φ z) Set.univ x ↔ IsMinOn φ Set.univ x := by
  rw [isMaxOn_univ_iff, isMinOn_univ_iff]
  constructor
  · intro hx u
    exact EReal.neg_le_neg_iff.1 (hx u)
  · intro hx u
    exact EReal.neg_le_neg_iff.2 (hx u)

/-- The subdifferential at `x` is the set of dual vectors maximizing the affine-minus-conjugate objective. -/
public theorem subdifferential_eq_argmax_affine_minus_conjugate
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) (x : E) :
    ∂ f(x) = {y | IsMaxOn (fun y' : Module.Dual ℝ E ↦ (y' x : EReal) - conjugate_function f y') Set.univ y} := by
  ext y
  exact mem_subdifferential_iff_isMaxOn_affine_minus_conjugate f hf_proper hf_closed hf_convex x y

/-- The subdifferential at the origin is the minimizer set of the conjugate. -/
public theorem subdifferential_zero_eq_argmin_conjugate
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) :
    ∂ f(0) = {y | IsMinOn (conjugate_function f) Set.univ y} := by
  rw [subdifferential_eq_argmax_affine_minus_conjugate f hf_proper hf_closed hf_convex (0 : E)]
  ext y
  simpa using (isMaxOn_univ_neg_iff_isMinOn_univ (φ := conjugate_function f) (x := y))

/-- The conjugate subdifferential at `y` is the evaluation image of primal affine-minus-function maximizers. -/
public theorem subdifferential_conjugate_eq_eval_image_argmax_affine_minus
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) (y : Module.Dual ℝ E) :
    ∂ (conjugate_function f)(y) =
      (Module.Dual.eval ℝ E) '' {x | IsMaxOn (fun x' : E ↦ (y x' : EReal) - f x') Set.univ x} := by
  have hpointwise : ∀ x : E, Module.Dual.eval ℝ E x ∈ ∂ (conjugate_function f)(y) ↔
      IsMaxOn (fun x' : E ↦ (y x' : EReal) - f x') Set.univ x := by
    intro x
    have hyx_ne_top : (y x : EReal) ≠ ⊤ := EReal.coe_ne_top (y x)
    have hconj_ne_bot : conjugate_function f y ≠ ⊥ := conjugateFunctionNeBot_ofProper f hf_proper y
    have hpair : Module.Dual.eval ℝ E x ∈ ∂ (conjugate_function f)(y) ↔
        (y x : EReal) = f x + conjugate_function f y :=
      (pairing_eq_add_conjugate_iff_eval_mem_subdifferential_conjugate f hf_proper hf_closed hf_convex x y).symm
    have hsub : (y x : EReal) = f x + conjugate_function f y ↔ conjugate_function f y = (y x : EReal) - f x := by
      simpa [add_comm] using (eq_add_iff_left_eq_sub_of_ne_bot hconj_ne_bot (hf_proper.ne_bot x) hyx_ne_top)
    exact hpair.trans <| hsub.trans (conjugate_function_eq_iff_isMaxOn_pairing_sub_function f x y)
  ext z
  constructor
  · intro hz
    let x : E := (Module.evalEquiv ℝ E).symm z
    have hz_eval : Module.Dual.eval ℝ E x = z := by
      change (Module.evalEquiv ℝ E) ((Module.evalEquiv ℝ E).symm z) = z
      exact (Module.evalEquiv ℝ E).apply_symm_apply z
    have hx := (hpointwise x).mp (by simpa [hz_eval] using hz)
    exact ⟨x, hx, hz_eval⟩
  · rintro ⟨x, hx, rfl⟩
    exact (hpointwise x).mpr hx

/-- Evaluation membership in the conjugate subdifferential is equivalent to primal affine maximization. -/
public theorem eval_mem_subdifferential_conjugate_iff_isMaxOn_affine_minus
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (y : Module.Dual ℝ E) (x : E) :
    Module.Dual.eval ℝ E x ∈ ∂ (conjugate_function f)(y) ↔
      IsMaxOn (fun x' : E ↦ (y x' : EReal) - f x') Set.univ x := by
  rw [subdifferential_conjugate_eq_eval_image_argmax_affine_minus f hf_proper hf_closed hf_convex y]
  constructor
  · rintro ⟨x', hx', hEval⟩
    have hxEq : x' = x := Module.eval_apply_injective ℝ hEval
    simpa [hxEq] using hx'
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- At the zero dual vector, the conjugate subdifferential is the evaluation image of minimizers of `f`. -/
public theorem subdifferential_conjugate_zero_eq_eval_image_argmin
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) :
    ∂ (conjugate_function f)(0) = (Module.Dual.eval ℝ E) '' {x | IsMinOn f Set.univ x} := by
  rw [subdifferential_conjugate_eq_eval_image_argmax_affine_minus f hf_proper hf_closed hf_convex (0 : Module.Dual ℝ E)]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, ?_, rfl⟩
    exact (isMaxOn_univ_neg_iff_isMinOn_univ (φ := f) (x := x)).mp (by simpa using hx)
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, ?_, rfl⟩
    simpa using (isMaxOn_univ_neg_iff_isMinOn_univ (φ := f) (x := x)).mpr hx

end

end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Suppose `f` is proper, lower semicontinuous and convex on a finite-dimensional real
inner-product space and its primal conjugate is everywhere finite. If `x` is a Euclidean
subgradient of the real-valued primal conjugate at `g`, then the Riesz functional of `g`
belongs to the algebraic subdifferential of `f` at `x`. -/
lemma mem_subdifferential_of_memEuclideanSubdifferentialAt_primalConjugate
    (f : E → EReal)
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f)
    (hf_convex : is_convex_function f)
    (hfinite : ∀ z : E, conjugate_function_primal f z ≠ ⊥ ∧ conjugate_function_primal f z < ⊤)
    {x g : E}
    (hx : x ∈ euclideanSubdifferentialAt (fun y : E ↦ (conjugate_function_primal f y).toReal) g) :
    (toDualMap ℝ E g : Module.Dual ℝ E) ∈ ∂ f(x) := by
  let fStarLift : E → EReal := fun z ↦ ((conjugate_function_primal f z).toReal : EReal)
  have hfStarLift_eq (z : E) : fStarLift z = conjugate_function_primal f z := by
    -- Finite-valuedness lets us stay on the canonical `EReal` spelling of the primal conjugate.
    simpa [fStarLift] using
      (EReal.coe_toReal (ne_of_lt (hfinite z).2) (hfinite z).1)
  have hfStarLift_proper : IsProperExtendedRealFunction fStarLift := by
    -- The real lift of an everywhere-finite function is automatically proper.
    constructor
    · intro z
      simp [fStarLift]
    · refine ⟨g, ?_⟩
      rw [mem_effective_domain, hfStarLift_eq]
      exact (hfinite g).2
  have hx' : (toDualMap ℝ E x : Module.Dual ℝ E) ∈ ∂ fStarLift(g) := by
    -- Rewrite the Euclidean subgradient membership back to the owner subdifferential.
    rw [mem_euclideanSubdifferentialAt_iff, subdifferentialAt, mem_strongDualSubdifferential] at hx
    simpa [fStarLift] using hx
  have hpair :
      (((toDualMap ℝ E x : Module.Dual ℝ E) g : ℝ) : EReal) =
        fStarLift g + conjugate_function fStarLift (toDualMap ℝ E x) := by
    -- Fenchel--Young equality is the canonical starting point for the conjugate-side argmax view.
    exact
      (pairing_eq_add_conjugate_iff_mem_subdifferential_of_proper
        fStarLift hfStarLift_proper g (toDualMap ℝ E x)).2 hx'
  have hpair_ne_top :
      (((toDualMap ℝ E x : Module.Dual ℝ E) g : ℝ) : EReal) ≠ ⊤ :=
    EReal.coe_ne_top _
  have hconj_ne_bot :
      conjugate_function fStarLift (toDualMap ℝ E x) ≠ ⊥ :=
    conjugate_function_ne_bot_of_proper fStarLift hfStarLift_proper (toDualMap ℝ E x)
  have hconj_eq :
      conjugate_function fStarLift (toDualMap ℝ E x) =
        (((toDualMap ℝ E x : Module.Dual ℝ E) g : ℝ) : EReal) - fStarLift g := by
    -- Express Fenchel--Young equality as equality with the pairing difference.
    exact
      (eq_add_iff_left_eq_sub_of_ne_bot
        hconj_ne_bot
        (hfStarLift_proper.ne_bot g)
        hpair_ne_top).mp
        (by simpa [add_comm] using hpair)
  have hmax_left :
      IsMaxOn
        (fun z : E ↦
          ((((toDualMap ℝ E x : Module.Dual ℝ E) z : ℝ)) : EReal) - fStarLift z)
        Set.univ
        g := by
    -- The primal-conjugate Fenchel equality is equivalent to primal argmax attainment at `g`.
    exact
      (conjugate_function_eq_iff_isMaxOn_pairing_sub_function
        fStarLift g (toDualMap ℝ E x)).mp hconj_eq
  have htoDualMap_surjective :
      Function.Surjective (fun z : E ↦ (toDualMap ℝ E z : Module.Dual ℝ E)) := by
    intro y
    refine ⟨(InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap y), ?_⟩
    ext u
    simp
  have hobjective_eq (z : E) :
      ((((toDualMap ℝ E x : Module.Dual ℝ E) z : ℝ)) : EReal) - fStarLift z =
        ((toDualMap ℝ E z : Module.Dual ℝ E) x : EReal) -
          conjugate_function f (toDualMap ℝ E z) := by
    -- The two argmax objectives coincide after the Riesz change of variables.
    rw [hfStarLift_eq z, conjugate_function_primal_apply]
    simp [InnerProductSpace.toDualMap_apply_apply, real_inner_comm]
  have hmax_right :
      IsMaxOn
        (fun y : Module.Dual ℝ E ↦ (y x : EReal) - conjugate_function f y)
        Set.univ
        (toDualMap ℝ E g : Module.Dual ℝ E) := by
    -- Transfer the primal argmax statement to the dual by surjectivity of the Riesz map.
    rw [isMaxOn_univ_iff] at hmax_left ⊢
    intro y
    rcases htoDualMap_surjective y with ⟨z, rfl⟩
    rw [← hobjective_eq z, ← hobjective_eq g]
    exact hmax_left z
  -- The dual argmax criterion gives primal subgradient membership.
  exact
    (mem_subdifferential_iff_isMaxOn_affine_minus_conjugate
      f hf_proper hf_closed hf_convex x (toDualMap ℝ E g)).2 hmax_right

end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A subgradient `y` of a proper function `f` at `x` gives the bidual evaluation
subgradient at `y` of the Fenchel conjugate of `f`. -/
lemma eval_mem_subdifferential_conjugate_of_mem_subdifferential
    {f : E → EReal} (hf_proper : IsProperExtendedRealFunction f)
    {x : E} {y : Module.Dual ℝ E} (hy : y ∈ ∂f(x)) :
    Module.Dual.eval ℝ E x ∈ ∂ (conjugate_function f)(y) := by
  have hx : x ∈ effective_domain f := (mem_subdifferential.mp hy).1
  have h_ne_bot : ∀ z ∈ effective_domain f, f z ≠ ⊥ := fun z _ ↦ hf_proper.ne_bot z
  have hupper : conjugate_function f y ≤ (y x : EReal) - f x := by
    -- Control each conjugate witness by the supporting hyperplane coming from `hy`.
    rw [conjugate_function_apply]
    refine sSup_le ?_
    rintro _ ⟨z, rfl⟩
    by_cases hz : z ∈ effective_domain f
    · have hsub_real :
          y (z - x) ≤ (f z).toReal - (f x).toReal :=
        subgradient_eval_le_toReal_sub f x z h_ne_bot hx hz hy
      have hpair_real : y z - (f z).toReal ≤ y x - (f x).toReal := by
        have hlin : y (z - x) = y z - y x := by
          simp
        linarith
      have hfx_eq : f x = (((f x).toReal : ℝ) : EReal) :=
        (EReal.coe_toReal (ne_of_lt hx) (hf_proper.ne_bot x)).symm
      have hfz_eq : f z = (((f z).toReal : ℝ) : EReal) :=
        (EReal.coe_toReal (ne_of_lt hz) (hf_proper.ne_bot z)).symm
      -- Convert the real inequality back to the owner `EReal` form.
      change (y z : EReal) - f z ≤ (y x : EReal) - f x
      rw [hfx_eq, hfz_eq]
      simpa [EReal.coe_sub] using (EReal.coe_le_coe hpair_real)
    · have hztop : f z = ⊤ := by
        exact le_antisymm le_top (not_lt.mp (by simpa [mem_effective_domain] using hz))
      simp [hztop]
  have hlower : (y x : EReal) - f x ≤ conjugate_function f y := by
    -- The support value at `x` is one term in the defining supremum of the conjugate.
    rw [conjugate_function_apply]
    exact le_sSup (Set.mem_range_self x)
  have hEq : conjugate_function f y = (y x : EReal) - f x :=
    le_antisymm hupper hlower
  have hx_top : f x ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hx)
  lift f x to ℝ using ⟨hx_top, hf_proper.ne_bot x⟩ with fx hfx
  have hy_finite :
      conjugate_function f y = (((y x - fx : ℝ)) : EReal) := by
    calc
      conjugate_function f y = (y x : EReal) - ((fx : ℝ) : EReal) := hEq
      _ = (((y x - fx : ℝ)) : EReal) := by simp [EReal.coe_sub]
  have hy_eff : y ∈ effective_domain (conjugate_function f) := by
    -- Fenchel equality identifies the conjugate value with a finite affine support value.
    rw [mem_effective_domain, hy_finite]
    exact EReal.coe_lt_top (y x - fx)
  rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain]
  refine ⟨hy_eff, ?_⟩
  intro y' hy'
  -- The pointwise lower bound in the conjugate definition is exactly the dual-side subgradient
  -- inequality once we rewrite through Fenchel equality at `y`.
  have hy'_lower : (y' x : EReal) - f x ≤ conjugate_function f y' := by
    rw [conjugate_function_apply]
    exact le_sSup (Set.mem_range_self x)
  have hpair :
      conjugate_function f y +
          (((Module.Dual.eval ℝ E x) (y' - y) : ℝ) : EReal) =
        (y' x : EReal) - f x := by
    rw [hy_finite, ← hfx]
    have heval : ((Module.Dual.eval ℝ E x) (y' - y) : ℝ) = y' x - y x := by
      simp [Module.Dual.eval_apply]
    rw [heval]
    change
      (((y x - fx : ℝ)) : EReal) + (((y' x - y x : ℝ)) : EReal) =
        (((y' x : ℝ) - fx : ℝ) : EReal)
    rw [← EReal.coe_add]
    congr 1
    ring
  rw [hpair]
  exact hy'_lower

variable [FiniteDimensional ℝ E]

/-- For a proper lower semicontinuous convex function, bidual evaluation at `x`
belonging to the conjugate subdifferential at `y` gives the primal subgradient `y` at `x`. -/
lemma mem_subdifferential_of_eval_mem_subdifferential_conjugate
    {f : E → EReal}
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f)
    (hf_convex : is_convex_function f)
    {x : E} {y : Module.Dual ℝ E}
    (hy : Module.Dual.eval ℝ E x ∈ ∂(conjugate_function f)(y)) :
    y ∈ ∂ f(x) := by
  exact (pairing_eq_add_conjugate_iff_mem_subdifferential_of_proper f hf_proper x y).1
    ((pairing_eq_add_conjugate_iff_eval_mem_subdifferential_conjugate
      f hf_proper hf_closed hf_convex x y).2 hy)

/-- When a proper lower semicontinuous convex function has a finite primal conjugate,
Riesz subgradient membership for its real-part lift is equivalent to bidual evaluation
membership for the algebraic Fenchel conjugate. -/
lemma conjugate_function_primal.mem_subdifferential_iff_eval
    {f : E → EReal}
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f)
    (hf_convex : is_convex_function f)
    (hfinite : ∀ z : E, conjugate_function_primal f z ≠ ⊥ ∧ conjugate_function_primal f z < ⊤)
    {x g : E} :
    ((toDualMap ℝ E x : Module.Dual ℝ E) ∈
        ∂ (fun y : E ↦ ((conjugate_function_primal f y).toReal : EReal))(g)) ↔
      Module.Dual.eval ℝ E x ∈ ∂ (conjugate_function f)(toDualMap ℝ E g) := by
  let fStarReal : E → EReal := fun z ↦ ((conjugate_function_primal f z).toReal : EReal)
  have hfStarReal_eq (z : E) : fStarReal z = conjugate_function_primal f z := by
    -- The finiteness hypothesis lets us stay on one `EReal` spelling for the primal conjugate.
    simpa [fStarReal] using
      (EReal.coe_toReal (ne_of_lt (hfinite z).2) (hfinite z).1)
  have hfStarReal_proper : IsProperExtendedRealFunction fStarReal := by
    -- The real-lifted primal conjugate is everywhere finite, hence proper.
    constructor
    · intro z
      simp [fStarReal]
    · refine ⟨g, ?_⟩
      rw [mem_effective_domain, hfStarReal_eq]
      exact (hfinite g).2
  have hleft :
      ((toDualMap ℝ E x : Module.Dual ℝ E) ∈ ∂ fStarReal(g)) ↔
        IsMaxOn
          (fun z : E ↦ (((toDualMap ℝ E x : Module.Dual ℝ E) z : ℝ) : EReal) - fStarReal z)
          Set.univ
          g := by
    have hpair :
        ((toDualMap ℝ E x : Module.Dual ℝ E) ∈ ∂ fStarReal(g)) ↔
          ((((toDualMap ℝ E x : Module.Dual ℝ E) g : ℝ)) : EReal) =
            fStarReal g + conjugate_function fStarReal (toDualMap ℝ E x) := by
      simpa using
        (pairing_eq_add_conjugate_iff_mem_subdifferential_of_proper
          fStarReal hfStarReal_proper g (toDualMap ℝ E x)).symm
    have hsub :
        ((((toDualMap ℝ E x : Module.Dual ℝ E) g : ℝ)) : EReal) =
            fStarReal g + conjugate_function fStarReal (toDualMap ℝ E x) ↔
          conjugate_function fStarReal (toDualMap ℝ E x) =
            ((((toDualMap ℝ E x : Module.Dual ℝ E) g : ℝ)) : EReal) - fStarReal g := by
      have hpair_ne_top :
          ((((toDualMap ℝ E x : Module.Dual ℝ E) g : ℝ)) : EReal) ≠ ⊤ :=
        EReal.coe_ne_top _
      have hconj_ne_bot :
          conjugate_function fStarReal (toDualMap ℝ E x) ≠ ⊥ :=
        conjugate_function_ne_bot_of_proper fStarReal hfStarReal_proper (toDualMap ℝ E x)
      -- Isolate the conjugate value to apply the primal maximizer criterion.
      simpa [add_comm] using
        (eq_add_iff_left_eq_sub_of_ne_bot
          hconj_ne_bot (hfStarReal_proper.ne_bot g) hpair_ne_top)
    exact hpair.trans <|
      hsub.trans <|
        (conjugate_function_eq_iff_isMaxOn_pairing_sub_function
          fStarReal g (toDualMap ℝ E x))
  have hright :
      Module.Dual.eval ℝ E x ∈ ∂ (conjugate_function f)(toDualMap ℝ E g) ↔
        IsMaxOn
          (fun y : Module.Dual ℝ E ↦ (y x : EReal) - conjugate_function f y)
          Set.univ
          (toDualMap ℝ E g : Module.Dual ℝ E) := by
    have hmem :
        Module.Dual.eval ℝ E x ∈ ∂ (conjugate_function f)(toDualMap ℝ E g) ↔
          (toDualMap ℝ E g : Module.Dual ℝ E) ∈ ∂ f(x) := by
      constructor
      · intro hy
        exact
          mem_subdifferential_of_eval_mem_subdifferential_conjugate
            hf_proper hf_closed hf_convex hy
      · intro hy
        exact eval_mem_subdifferential_conjugate_of_mem_subdifferential hf_proper hy
    have hpair :
        (toDualMap ℝ E g : Module.Dual ℝ E) ∈ ∂ f(x) ↔
          ((((toDualMap ℝ E g : Module.Dual ℝ E) x : ℝ)) : EReal) =
            f x + conjugate_function f (toDualMap ℝ E g) := by
      -- The primal Fenchel equality packages the subgradient witness on the original owner.
      simpa using
        (pairing_eq_add_conjugate_iff_mem_subdifferential_of_proper
          f hf_proper x (toDualMap ℝ E g)).symm
    have hsub :
        ((((toDualMap ℝ E g : Module.Dual ℝ E) x : ℝ)) : EReal) =
            f x + conjugate_function f (toDualMap ℝ E g) ↔
          f x =
            ((((toDualMap ℝ E g : Module.Dual ℝ E) x : ℝ)) : EReal) -
              conjugate_function f (toDualMap ℝ E g) := by
      have hpair_ne_top :
          ((((toDualMap ℝ E g : Module.Dual ℝ E) x : ℝ)) : EReal) ≠ ⊤ :=
        EReal.coe_ne_top _
      have hconj_ne_bot :
          conjugate_function f (toDualMap ℝ E g) ≠ ⊥ :=
        conjugate_function_ne_bot_of_proper f hf_proper (toDualMap ℝ E g)
      -- This is the normal form expected by the dual argmax bridge for `f`.
      exact
        (eq_add_iff_left_eq_sub_of_ne_bot
          (hf_proper.ne_bot x) hconj_ne_bot hpair_ne_top)
    exact hmem.trans <|
      hpair.trans <|
      hsub.trans <|
        (self_eq_pairing_sub_conjugate_iff_isMaxOn_dual_of_proper_closed_convex
          f hf_proper hf_closed hf_convex x (toDualMap ℝ E g))
  have htoDualMap_surjective :
      Function.Surjective (fun z : E ↦ (toDualMap ℝ E z : Module.Dual ℝ E)) := by
    intro y
    refine ⟨(InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap y), ?_⟩
    ext u
    -- Finite dimensionality identifies the algebraic dual with the Riesz image of a primal vector.
    simp
  have hmax_equiv :
      IsMaxOn
          (fun z : E ↦ (((toDualMap ℝ E x : Module.Dual ℝ E) z : ℝ) : EReal) - fStarReal z)
          Set.univ
          g ↔
        IsMaxOn
          (fun y : Module.Dual ℝ E ↦ (y x : EReal) - conjugate_function f y)
          Set.univ
          (toDualMap ℝ E g : Module.Dual ℝ E) := by
    have hobjective_eq (z : E) :
        ((((toDualMap ℝ E x : Module.Dual ℝ E) z : ℝ)) : EReal) - fStarReal z =
          ((toDualMap ℝ E z : Module.Dual ℝ E) x : EReal) -
            conjugate_function f (toDualMap ℝ E z) := by
      -- Both argmax objectives are the same after rewriting the primal conjugate through the
      -- Riesz map and commuting the inner product.
      rw [hfStarReal_eq z, conjugate_function_primal_apply]
      simp [InnerProductSpace.toDualMap_apply_apply, real_inner_comm]
    rw [isMaxOn_univ_iff, isMaxOn_univ_iff]
    constructor
    · intro hgmax y
      rcases htoDualMap_surjective y with ⟨z, hz⟩
      -- After the Riesz change of variables, the two argmax objectives are identical.
      have htarget :
          ((toDualMap ℝ E z : Module.Dual ℝ E) x : EReal) -
              conjugate_function f (toDualMap ℝ E z) ≤
            ((toDualMap ℝ E g : Module.Dual ℝ E) x : EReal) -
              conjugate_function f (toDualMap ℝ E g) := by
        rw [← hobjective_eq z, ← hobjective_eq g]
        exact hgmax z
      simpa [hz] using htarget
    · intro hymax z
      -- The reverse implication is the same normalization read from right to left.
      have htarget :
          ((toDualMap ℝ E z : Module.Dual ℝ E) x : EReal) -
              conjugate_function f (toDualMap ℝ E z) ≤
            ((toDualMap ℝ E g : Module.Dual ℝ E) x : EReal) -
              conjugate_function f (toDualMap ℝ E g) :=
        hymax (toDualMap ℝ E z : Module.Dual ℝ E)
      rw [hobjective_eq z, hobjective_eq g]
      exact htarget
  exact hleft.trans <| hmax_equiv.trans hright.symm

/-- For a proper lower semicontinuous convex function with a finite primal conjugate,
a bidual evaluation subgradient at the Riesz image of `g` is equivalent to a Euclidean
subgradient of the real part of the primal conjugate at `g`. -/
lemma conjugate_function_primal.eval_mem_iff_euclideanSubdifferentialAt
    {f : E → EReal}
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f)
    (hf_convex : is_convex_function f)
    (hfinite : ∀ y : E, conjugate_function_primal f y ≠ ⊥ ∧ conjugate_function_primal f y < ⊤)
    {x g : E} :
    Module.Dual.eval ℝ E x ∈ subdifferential (conjugate_function f) (toDualMap ℝ E g) ↔
      x ∈ euclideanSubdifferentialAt (fun y : E ↦ (conjugate_function_primal f y).toReal) g := by
  rw [mem_euclideanSubdifferentialAt_iff, subdifferentialAt, mem_strongDualSubdifferential]
  exact
    (conjugate_function_primal.mem_subdifferential_iff_eval
      hf_proper hf_closed hf_convex hfinite).symm

end

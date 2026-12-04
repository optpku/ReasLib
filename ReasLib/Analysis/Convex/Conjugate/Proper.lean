/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Analysis.Convex.Conjugate
public import ReasLib.Analysis.Convex.SubdifferentialExistence

/-!
# Properness of Fenchel conjugates

A finite primal value gives a finite lower bound on every conjugate value.
A subgradient gives a finite upper bound at its dual slope, so the conjugate
of a proper convex function on a finite-dimensional real normed space has
nonempty effective domain and is proper. The module also gives properness
for the conjugate realized on a proper real inner-product space via the
Riesz map.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 4.
-/

universe u

open InnerProductSpace (toDualMap)

@[expose] public section

/-- A subgradient bounds the Fenchel conjugate by its affine support value. -/
lemma conjugate_function_le_pairing_sub_of_mem_subdifferential
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) (hproper : IsProperExtendedRealFunction f)
    {x : E} {g : Module.Dual ℝ E} (hg : g ∈ ∂ f(x)) :
    conjugate_function f g ≤ (g x : EReal) - f x := by
  have hx : x ∈ effective_domain f := by
    rw [mem_subdifferential] at hg
    exact hg.1
  rw [conjugate_function_apply]
  have hne_bot : ∀ z ∈ effective_domain f, f z ≠ ⊥ :=
    fun z _ ↦ hproper.ne_bot z
  refine sSup_le ?_
  rintro _ ⟨z, rfl⟩
  by_cases hz : z ∈ effective_domain f
  · have hsub_real :
        g (z - x) ≤ (f z).toReal - (f x).toReal :=
      subgradient_eval_le_toReal_sub f x z hne_bot hx hz hg
    have hpair_real : g z - (f z).toReal ≤ g x - (f x).toReal := by
      have hlin : g (z - x) = g z - g x := by simp
      linarith [hsub_real, hlin]
    have hfx_eq : f x = (((f x).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal (ne_of_lt hx) (hproper.ne_bot x)).symm
    have hfz_eq : f z = (((f z).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal (ne_of_lt hz) (hproper.ne_bot z)).symm
    change (g z : EReal) - f z ≤ (g x : EReal) - f x
    rw [hfx_eq, hfz_eq]
    simpa [EReal.coe_sub] using EReal.coe_le_coe hpair_real
  · have hzf_top : f z = ⊤ := by
      refine le_antisymm le_top (not_lt.mp ?_)
      simpa [mem_effective_domain] using hz
    simp [hzf_top]

/-- A subgradient witness places the dual vector in the effective domain of the conjugate. -/
lemma mem_effective_domain_conjugate_function_of_mem_subdifferential
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) (hproper : IsProperExtendedRealFunction f)
    {x : E} {g : Module.Dual ℝ E} (hg : g ∈ ∂ f(x)) :
    g ∈ effective_domain (conjugate_function f) := by
  have hx : x ∈ effective_domain f := by
    rw [mem_subdifferential] at hg
    exact hg.1
  lift f x to ℝ using ⟨hx.ne, hproper.ne_bot x⟩ with fx hfx
  have hfinite : ((g x : EReal) - f x) < ⊤ := by
    rw [← hfx]
    simpa [EReal.coe_sub] using EReal.coe_lt_top (g x - fx)
  refine mem_effective_domain.mpr ?_
  exact lt_of_le_of_lt
    (conjugate_function_le_pairing_sub_of_mem_subdifferential f hproper hg) hfinite

/-- The conjugate of a proper convex extended-real-valued function is proper in finite-dimensional
real normed spaces. -/
theorem isProperExtendedRealFunction_conjugate_function
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → EReal) (hproper : IsProperExtendedRealFunction f)
    (hconvex : is_convex_function f) :
    IsProperExtendedRealFunction (conjugate_function f) := by
  refine ⟨conjugate_function_ne_bot_of_proper f hproper, ?_⟩
  rcases exists_subdifferentiable_point_in_effective_domain_of_proper_convex f hproper hconvex with
    ⟨x, _hx, hxsub⟩
  rcases hxsub with ⟨g, hg⟩
  exact ⟨g, mem_effective_domain_conjugate_function_of_mem_subdifferential f hproper hg⟩

/-- Compatibility theorem exposing properness of the conjugate with an explicit properness input. -/
theorem instIsProperExtendedRealFunctionConjugateFunction
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → EReal) [hproper : IsProperExtendedRealFunction f]
    (hconvex : is_convex_function f) :
    IsProperExtendedRealFunction (conjugate_function f) :=
  isProperExtendedRealFunction_conjugate_function f hproper hconvex

/-- The Fenchel conjugate of a proper extended-real-valued function never equals bottom. -/
theorem conjugate_function_ne_bot
    {E : Type u} [AddCommGroup E] [Module ℝ E]
    (f : E → EReal) (hproper : IsProperExtendedRealFunction f) (y : Module.Dual ℝ E) :
    conjugate_function f y ≠ ⊥ := by
  rcases hproper.effective_domain_nonempty with ⟨z, hz⟩
  lift f z to ℝ using ⟨hz.ne, hproper.ne_bot z⟩ with fz hfz
  have hz' : ((y z : EReal) - f z) ≤ conjugate_function f y := by
    rw [conjugate_function_apply]
    exact le_sSup (Set.mem_range_self z)
  have hterm_ne_bot : ((y z : EReal) - f z) ≠ ⊥ := by
    rw [← hfz]
    simpa [EReal.coe_sub] using EReal.coe_ne_bot (y z - fz)
  exact bot_lt_iff_ne_bot.mp <| (bot_lt_iff_ne_bot.mpr hterm_ne_bot).trans_le hz'

/-- The effective domain of the conjugate of a proper convex function is nonempty in finite
-dimensional real normed spaces. -/
theorem conjugate_function_effective_domain_nonempty
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → EReal) (hproper : IsProperExtendedRealFunction f)
    (hconvex : is_convex_function f) :
    (effective_domain (conjugate_function f)).Nonempty := by
  exact (isProperExtendedRealFunction_conjugate_function f hproper hconvex).effective_domain_nonempty

/-- The Fenchel conjugate of a proper convex function on a proper real inner product space is
proper when realized on the primal space through the Riesz map. -/
theorem conjugate_function_primal_proper_of_proper_convex
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_convex : is_convex_function f) :
    IsProperExtendedRealFunction (conjugate_function_primal f) := by
  -- Local instance justification (proof-local temporary data): ProperSpace E yields local compactness and hence FiniteDimensional ℝ E, needed by the finite-dimensional subdifferential existence theorem and Riesz surjectivity; keep it proof-local.
  letI : FiniteDimensional ℝ E := FiniteDimensional.of_locallyCompactSpace ℝ
  have hconj_ne_bot (y : Module.Dual ℝ E) : conjugate_function f y ≠ ⊥ := by
    rcases hf_proper.effective_domain_nonempty with ⟨z, hz⟩
    lift f z to ℝ using ⟨hz.ne, hf_proper.ne_bot z⟩ with fz hfz
    have hz' : ((y z : EReal) - f z) ≤ conjugate_function f y := by
      rw [conjugate_function_apply]
      exact le_sSup (Set.mem_range_self z)
    have hterm_ne_bot : ((y z : EReal) - f z) ≠ ⊥ := by
      rw [← hfz]
      simpa [EReal.coe_sub] using EReal.coe_ne_bot (y z - fz)
    exact bot_lt_iff_ne_bot.mp <|
      (bot_lt_iff_ne_bot.mpr hterm_ne_bot).trans_le hz'
  refine ⟨?_, ?_⟩
  · intro x
    simpa [conjugate_function_primal_apply] using hconj_ne_bot (toDualMap ℝ E x)
  · rcases exists_subdifferentiable_point_in_effective_domain_of_proper_convex
      f hf_proper hf_convex with ⟨x, _, ⟨g, hg⟩⟩
    have hg_eff : g ∈ effective_domain (conjugate_function f) :=
      mem_effective_domain_conjugate_function_of_mem_subdifferential f hf_proper hg
    let y' : StrongDual ℝ E := LinearMap.toContinuousLinearMap g
    rcases (InnerProductSpace.toDual ℝ E).surjective y' with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    change conjugate_function f (y' : Module.Dual ℝ E) < ⊤ at hg_eff
    simpa [conjugate_function_primal_apply] using hx ▸ hg_eff

end

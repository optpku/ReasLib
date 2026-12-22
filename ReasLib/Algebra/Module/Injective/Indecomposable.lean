/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Injective.Hull
public import ReasLib.CategoryTheory.Limits.BinaryBiproduct.Indecomposable
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.Ring.Epi
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Restrict
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Descent
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.RingTheory.LocalRing.Basic

/-!
# Endomorphisms of indecomposable injective modules

An endomorphism of an indecomposable injective module over a commutative ring
is a nonunit exactly when its kernel is nonzero. An injective endomorphism
has a left inverse by injectivity of the module. The resulting direct-sum
decomposition and indecomposability force the left inverse to have zero kernel,
so the endomorphism is invertible.
-/

@[expose] public section

universe u v

private theorem Module.End.isUnit_iff_ker_eq_bot_of_indecomposable_injective
    (R : Type u) (E : Type v) [CommRing R] [AddCommGroup E] [Module R E]
    [Module.Injective R E]
    (hE : CategoryTheory.Indecomposable (ModuleCat.of R E)) (f : Module.End R E) :
    IsUnit f ↔ LinearMap.ker f = ⊥ := by
  constructor
  · intro hf
    exact LinearMap.ker_eq_bot_of_injective ((Module.End.isUnit_iff f).mp hf).1
  · intro hker
    have hf : Function.Injective f := LinearMap.ker_eq_bot.mp hker
    obtain ⟨g, hg⟩ := Module.Injective.out f hf (LinearMap.id : E →ₗ[R] E)
    have hgf : g.comp f = LinearMap.id := LinearMap.ext hg
    let e : (LinearMap.ker g × E) ≃ₗ[R] E :=
      lequivProdOfRightSplitExact (j := (LinearMap.ker g).subtype) (g := g) (f := f)
        (Submodule.subtype_injective _) (by simp) hgf
    let ec : ModuleCat.of R E ≅ ModuleCat.of R (LinearMap.ker g) ⊞ ModuleCat.of R E :=
      e.symm.toModuleIso ≪≫
        (ModuleCat.biprodIsoProd (ModuleCat.of R (LinearMap.ker g)) (ModuleCat.of R E)).symm
    rcases hE.2 _ _ ec with hzero | hzero
    · haveI : Subsingleton (LinearMap.ker g) := ModuleCat.subsingleton_of_isZero hzero
      have hgker : LinearMap.ker g = ⊥ := by
        apply (Submodule.eq_bot_iff _).mpr
        intro x hx
        exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : LinearMap.ker g) 0)
      apply (Module.End.isUnit_iff f).mpr
      refine ⟨hf, fun y => ⟨g y, ?_⟩⟩
      exact (LinearMap.ker_eq_bot.mp hgker) (hg (g y))
    · exact (hE.1 hzero).elim

/-- An endomorphism of an indecomposable injective module is a nonunit exactly when its
kernel is nonzero. -/
theorem Module.End.not_isUnit_iff_ker_ne_bot_of_indecomposable_injective
    (R : Type u) (E : Type v) [CommRing R] [AddCommGroup E] [Module R E]
    [Module.Injective R E]
    (hE : CategoryTheory.Indecomposable (ModuleCat.of R E))
    (f : Module.End R E) :
    ¬ IsUnit f ↔ LinearMap.ker f ≠ ⊥ :=
  not_congr (Module.End.isUnit_iff_ker_eq_bot_of_indecomposable_injective R E hE f)


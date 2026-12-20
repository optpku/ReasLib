/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Representability of presheaf derivations

This file packages the universal derivation interface from mathlib as a reusable target functor,
Hom equivalence, and `CorepresentableBy` witness.  Sheaf-level relative differentials specialize
this API while retaining their own sheafification bridge.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace PresheafOfModulesOfCommRing.Derivation'

variable {C : Type u} [Category.{v} C]
variable {S R : Cᵒᵖ ⥤ CommRingCat.{w}}

/-- Postcomposition sends a presheaf relative derivation to one with a new target module. -/
@[stacks 04BL "presheaf derivation postcomposition"]
noncomputable def map (φ : S ⟶ R)
    {M N : PresheafOfModulesOfCommRing R}
    (f : M ⟶ N) : M.Derivation' φ ⟶ N.Derivation' φ :=
  TypeCat.ofHom fun D ↦ D.postcomp f

/-- A universal presheaf derivation gives the representing Hom equivalence. -/
@[stacks 04BL "universal presheaf derivation equivalence"]
noncomputable def Universal.homEquiv
    {M : PresheafOfModulesOfCommRing R}
    {φ : S ⟶ R} (d : M.Derivation' φ) (h : d.Universal)
    (N : PresheafOfModulesOfCommRing R) :
    (M ⟶ N) ≃ N.Derivation' φ where
  toFun f := d.postcomp f
  invFun := h.desc
  left_inv f := h.postcomp_injective _ _ (h.fac (d.postcomp f))
  right_inv := h.fac

end PresheafOfModulesOfCommRing.Derivation'

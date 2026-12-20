/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Tensor.Bilinear
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.SheafOfTypes

/-!
# Local descent of bilinear maps into a sheaf

This file extends the existing `PresheafOfModules.BilinearMap`.  The input presheaves
need not be sheaves: local preimages are compared on covering equalizer sieves, and
only the target is required to satisfy the actual sheaf condition.

The section data below are image-sieve local preimages followed by amalgamation in
the given target sheaf.  No inverse, tensor stability, or extension existence is
assumed in order to define them.  The remaining `sorry` terms are Prop proof debt.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v w

namespace PresheafOfModules.BilinearMap

variable {C : Type u} [Category.{v} C]
variable {R : Cᵒᵖ ⥤ CommRingCat.{w}} {J : GrothendieckTopology C}
variable {P₁ P₂ Q H : PresheafOfModules.{w} (ringPresheaf R)}

/-- Evaluate the original bilinear map at actual local preimages in its first input. -/
private def leftLocalFamily (f : P₁ ⟶ P₂) (b : BilinearMap R P₁ Q H)
    (U : Cᵒᵖ) (p : P₂.obj U) (q : Q.obj U) :
    Presieve.FamilyOfElements (H.presheaf ⋙ forget AddCommGrpCat.{w})
      (Presheaf.imageSieve ((toPresheaf (ringPresheaf R)).map f) p).arrows :=
  fun V a ha =>
    b.app (op V)
      (Presheaf.localPreimage ((toPresheaf (ringPresheaf R)).map f) p a ha)
      (Q.map a.op q)

section LeftLaws

-- Every needed local condition below is an explicit declaration binder.

end LeftLaws

section Right

variable {P Q₁ Q₂ : PresheafOfModules.{w} (ringPresheaf R)}
-- Explicit conditions are retained even in deferred Prop proofs.

end Right

end PresheafOfModules.BilinearMap

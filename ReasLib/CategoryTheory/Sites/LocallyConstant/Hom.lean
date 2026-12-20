/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Sites.SheafHom
public import ReasLib.CategoryTheory.Sites.LocallyConstant.FinitePresentation
import Mathlib.Tactic.CrossRefAttribute

/-!
# Local morphisms between module-valued sheaves

This file lifts Mathlib's type-valued `CategoryTheory.sheafHom'` to the natural
module-valued local-Hom sheaf for sheaves of modules over a fixed commutative ring.  It also
constructs the sheaf of local isomorphisms and records their locally constant behavior.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v w z

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {Λ : Type w} [CommRing Λ]

namespace LocalHom

variable (F G : Sheaf J (ModuleCat.{max u v w} Λ))

end LocalHom

namespace LocalIso

variable {D : Type w} [Category.{z} D]
variable (F G : Sheaf J D)

/-- The function restricting a local isomorphism along a morphism of the base site. -/
@[stacks 093T "local isomorphism restriction function"]
noncomputable def restrictFun {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (F.over X.unop ≅ G.over X.unop) →
      (F.over Y.unop ≅ G.over Y.unop) :=
  fun e ↦ (J.overMapPullback D f.unop).mapIso e

/-- Restriction of local isomorphisms, bundled as a morphism in `Type`. -/
@[stacks 093T "local isomorphism restriction"]
noncomputable def restrict {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (F.over X.unop ≅ G.over X.unop) ⟶
      (F.over Y.unop ≅ G.over Y.unop) :=
  TypeCat.ofHom (restrictFun F G f)

end LocalIso

section ConstantComparisons

variable [HasWeakSheafify J (ModuleCat.{max u v w} Λ)]

variable [HasWeakSheafify J (Type (max u v w))]

end ConstantComparisons

section LocallyConstantComparisons

variable [HasWeakSheafify J (ModuleCat.{max u v w} Λ)]
variable [∀ U : C, HasWeakSheafify (J.over U) (ModuleCat.{max u v w} Λ)]

variable [HasWeakSheafify J (Type (max u v w))]
variable [∀ U : C, HasWeakSheafify (J.over U) (Type (max u v w))]

end LocallyConstantComparisons

end CategoryTheory.Sheaf

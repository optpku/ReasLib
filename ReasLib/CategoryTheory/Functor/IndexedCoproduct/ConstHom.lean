/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Functor.IndexedCoproduct.HomFamily
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Constant-source Hom equivalences for indexed coproducts

For a `C`-valued presheaf `W` and `X : C`, the functor `homFromConst X W` records the
degreewise morphisms `X ⟶ W.obj Delta`.  A compatible family from the constant presheaf on
`X` is exactly a natural transformation into this functor.  Composing that identification with
the indexed-coproduct Hom-family universal property gives the category-generic tensor-Hom
equivalence used by simplicial copowers.
-/

@[expose] public section

open CategoryTheory.Limits Opposite

noncomputable section

universe w i d v u

namespace CategoryTheory.Functor

variable {D : Type i} [Category.{d} D] {C : Type u} [Category.{v} C]

/-- The type-valued presheaf of degreewise morphisms from a fixed object into a
`C`-valued presheaf. -/
@[stacks 017D "constant-source mapping presheaf"]
abbrev homFromConst (X : C) (W : Dᵒᵖ ⥤ C) : Dᵒᵖ ⥤ Type v :=
  W ⋙ coyoneda.obj (op X)

namespace homFromConst

/-- Postcomposition in the target presheaf induces a morphism between constant-source mapping
presheaves. -/
@[stacks 017D "constant-source mapping presheaf target variance"]
def postcomp (X : C) {W₁ W₂ : Dᵒᵖ ⥤ C} (g : W₁ ⟶ W₂) :
    Functor.homFromConst X W₁ ⟶ Functor.homFromConst X W₂ :=
  Functor.whiskerRight g (coyoneda.obj (op X))

/-- Precomposition in the source object induces a morphism between constant-source mapping
presheaves. -/
@[stacks 017D "constant-source mapping presheaf source variance"]
def precomp (W : Dᵒᵖ ⥤ C) {X Y : C} (f : X ⟶ Y) :
    Functor.homFromConst Y W ⟶ Functor.homFromConst X W :=
  Functor.whiskerLeft W (coyoneda.map f.op)

end homFromConst

namespace indexedCoprod.HomFamily

section ConstSource

variable {U : Dᵒᵖ ⥤ Type v} {X : C} {W : Dᵒᵖ ⥤ C}

/-- The component of the natural transformation associated to a compatible family with
constant source. -/
@[stacks 017D "constant-source compatible family component"]
def toNatTrans.app
    (F : Compatible U ((Functor.const Dᵒᵖ).obj X) W) (Delta : Dᵒᵖ) :
    U.obj Delta ⟶ (Functor.homFromConst X W).obj Delta :=
  TypeCat.ofHom (F.1 Delta)

/-- The Hom family underlying a natural transformation into a constant-source mapping
presheaf. -/
@[stacks 017D "constant-source natural transformation family"]
def ofNatTrans (a : U ⟶ Functor.homFromConst X W) :
    HomFamily U ((Functor.const Dᵒᵖ).obj X) W :=
  fun Delta x ↦ a.app Delta x

end ConstSource

section ConstSourceUlift

variable {U : Dᵒᵖ ⥤ Type w} {X : C} {W : Dᵒᵖ ⥤ C}

/-- The component of the universe-lifted natural transformation associated to a compatible
family with constant source. -/
@[stacks 017D "universe-lifted constant-source compatible family component"]
def toUliftNatTrans.app
    (F : Compatible U ((Functor.const Dᵒᵖ).obj X) W) (Delta : Dᵒᵖ) :
    (U ⋙ CategoryTheory.uliftFunctor.{v, w}).obj Delta ⟶
      (Functor.homFromConst X W ⋙ CategoryTheory.uliftFunctor.{w, v}).obj Delta :=
  TypeCat.ofHom fun x ↦ ULift.up (F.1 Delta x.down)

/-- The Hom family obtained by removing the universe lifts from a natural transformation between
the lifted index and constant-source mapping presheaves. -/
@[stacks 017D "constant-source family from a universe-lifted natural transformation"]
def ofUliftNatTrans
    (a : U ⋙ CategoryTheory.uliftFunctor.{v, w} ⟶
      Functor.homFromConst X W ⋙ CategoryTheory.uliftFunctor.{w, v}) :
    HomFamily U ((Functor.const Dᵒᵖ).obj X) W :=
  fun Delta x ↦ (a.app Delta (ULift.up x)).down

end ConstSourceUlift

end indexedCoprod.HomFamily

namespace indexedCoprod

namespace constHom

section ConstSource

variable {U : Dᵒᵖ ⥤ Type v} {X : C} {W : Dᵒᵖ ⥤ C}

end ConstSource

section Ulift

variable {U : Dᵒᵖ ⥤ Type w} {X : C} {W : Dᵒᵖ ⥤ C}

end Ulift

end constHom

end indexedCoprod

end CategoryTheory.Functor

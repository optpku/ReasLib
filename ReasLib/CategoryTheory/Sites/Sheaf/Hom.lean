/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.CategoryTheory.Sites.SheafHom

/-!
# Internal Hom for Type-valued sheaves

Mathlib defines the localized presheaf `presheafHom F G` and the corresponding
sheaf `sheafHom F G`. This module supplies the comparison with the internal Hom
of the functor category and the resulting cartesian-closed API for Type-valued
sheaves. The constructions are independent of a particular chapter or site
presentation.
-/

@[expose] public section

open CategoryTheory Limits CartesianMonoidalCategory Opposite
open scoped CartesianClosed

universe u v

noncomputable section

namespace CategoryTheory.Presheaf.Hom

variable {C : Type u} [Category.{v} C]

/-- The functor-category closed structure whose internal Hom is definitionally
`Functor.functorHom`. It is scoped to avoid competing globally with Mathlib's
extensionally equivalent same-universe construction. -/
scoped instance functorToTypesClosed : MonoidalClosed (Cᵒᵖ ⥤ Type (max u v)) :=
  FunctorToTypes.monoidalClosed

end CategoryTheory.Presheaf.Hom

namespace CategoryTheory.Presheaf.Hom.Functor

variable {C : Type u} [Category.{v} C]

/-- The co-Yoneda test functor underlying a section of `F.functorHom G` at `X`. -/
abbrev coYonedaUnop (X : Cᵒᵖ) : Cᵒᵖ ⥤ Type v :=
  (coyoneda.rightOp.obj X).unop

/-- The explicit forward objectwise map from localized morphisms to functor-category internal
Hom data. -/
def toApp
    (F G : Cᵒᵖ ⥤ Type (max u v)) (X : Cᵒᵖ) (alpha : (presheafHom F G).obj X) :
    ∀ (Y : Cᵒᵖ), (coYonedaUnop X).obj Y → (F.obj Y ⟶ G.obj Y) :=
  fun _ f ↦ alpha.app (op (Over.mk (Quiver.Hom.unop f)))

/-- The explicit backward objectwise map from functor-category internal Hom data to localized
morphisms. -/
def fromApp
    (F G : Cᵒᵖ ⥤ Type (max u v)) (X : Cᵒᵖ) (alpha : (F.functorHom G).obj X)
    (Y : (Over X.unop)ᵒᵖ) :
    ((Over.forget X.unop).op ⋙ F).obj Y ⟶ ((Over.forget X.unop).op ⋙ G).obj Y :=
  match Y with
  | op Y => alpha.app (op Y.left) Y.hom.op

end CategoryTheory.Presheaf.Hom.Functor

namespace CategoryTheory.Presheaf.Hom

variable {C : Type u} [Category.{v} C]

end CategoryTheory.Presheaf.Hom

namespace CategoryTheory.Sheaf.Hom.Functor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- The Type-valued sheaf closed structure induced by the `FunctorToTypes` presentation.
The local instance in its construction is a defeq pin: it selects the functor-category internal
Hom `Functor.functorHom` without changing global typeclass search. -/
@[reducible] noncomputable def monoidalClosed : MonoidalClosed (Sheaf J (Type (max u v))) :=
  -- Local instance justification (defeq pin): select the closed structure with internal Hom definitionally `Functor.functorHom`.
  letI : MonoidalClosed (Cᵒᵖ ⥤ Type (max u v)) := Presheaf.Hom.functorToTypesClosed
  inferInstance

/-- The internal-Hom functor associated to `monoidalClosed`. -/
noncomputable def ihom (G : Sheaf J (Type (max u v))) :
    Sheaf J (Type (max u v)) ⥤ Sheaf J (Type (max u v)) :=
  @CategoryTheory.ihom (Sheaf J (Type (max u v))) _ _ G
    (@MonoidalClosed.closed (Sheaf J (Type (max u v))) _ _ monoidalClosed G)

/-- The tensor/internal-Hom adjunction associated to the functor-Hom presentation. -/
noncomputable def adjunction (G : Sheaf J (Type (max u v))) :
    MonoidalCategory.tensorLeft G ⊣ ihom G :=
  -- Local instance justification (defeq pin): keep the adjunction definitionally aligned with the named `monoidalClosed` presentation.
  letI : MonoidalClosed (Sheaf J (Type (max u v))) := monoidalClosed
  CategoryTheory.ihom.adjunction G

end CategoryTheory.Sheaf.Hom.Functor

namespace CategoryTheory.Sheaf.Hom

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

end CategoryTheory.Sheaf.Hom

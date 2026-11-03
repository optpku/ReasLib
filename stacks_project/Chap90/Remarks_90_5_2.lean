/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.CategoryTheory.Cofibered.InGroupoids
public import ReasLib.CategoryTheory.Cofibered.Grothendieck
public import ReasLib.CategoryTheory.Cofibered.FiberIsoClass
public import ReasLib.CategoryTheory.Cofibered.Pushforward
public import ReasLib.CategoryTheory.Cofibered.Restriction
public import ReasLib.CategoryTheory.Cofibered.Pseudofunctor
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Bilimit
import StacksCheckRecall

@[expose] public section

universe u v w vS vB uF vF

namespace CategoryTheory

open Opposite Functor Bicategory
open scoped Bicategory BasedFunctor TwoFibreProduct

variable {C : Type u} [Category.{v} C]
variable {F : Type uF} [Category.{vF} F]
variable (p : F ⥤ C)

/- Remarks 90.5.2: categories cofibered in groupoids and their canonical constructions.
(1) The projection `p : F ⥤ C` is often omitted from the notation. -/
@[stacks 06GK] #check (CategoryTheory.CofiberedCategoryOver.Groupoids.{u, v, w, vS} C :
  Type max (w + 1) (vS + 1) u v)

/- Clause (2): `F(U)` is `p.Fiber U`, with objects over `U` and morphisms over `𝟙 U`;
`Mor_U(x,y)` is the hom type in that fibre. -/
#check (CategoryTheory.Functor.Fiber p : C → Type uF)

/- Clause (3): fibres are groupoids, so all their morphisms are isomorphisms;
`Aut_U(x)` denotes all self-morphisms of a fibre object, represented by `End x`. -/

variable (U : C) (x : p.Fiber U)
#check (CategoryTheory.End x : Type vF)

/- Clause (4): pushforwards are arrows lying over a base morphism; they are unique
up to unique vertical isomorphism. The chosen target is denoted `f_*x`. -/

/- Clause (5): a choice of pushforwards is a cleavage of `p.op`, available by choice. -/
#check (CategoryTheory.Functor.cleavageOp :
  (q : F ⥤ C) → [IsFibered.InGroupoids q.op] → q.op.Cleavage)

/- Clause (6): a choice of pushforwards yields a covariant pseudofunctor with the
standard groupoid fibres and the chosen pushforward fibre functors. -/

section Morphisms
variable {X Y : CofiberedCategoryOver.Groupoids.{u, v, w, vS} C} (φ : X ⟶ Y)
/- Clause (7): `Mor_C(X,Y)` consists of functors commuting with the projections. -/
#check (CategoryTheory.CofiberedCategoryOver.Groupoids.toBasedFunctor φ :
  X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
#check (CategoryTheory.CofiberedCategoryOver.Groupoids.comm φ :
  CofiberedCategoryOver.Groupoids.toFunctor φ ⋙ Y.p = X.p)

/- Clause (8): `Cof(C)` is a `(2,1)`-category; two-cells are natural transformations
whose components lie over identity base arrows. -/

variable {ψ : X ⟶ Y} (η : φ ⟶ ψ) (a : X.total)

end Morphisms

/- Clause (9): a groupoid-valued functor realizes as a cofibered category, with objects
`(U,x)`, morphisms `(f,a)` where `a : F(f)(x) ⟶ y`, and projection `(U,x) ↦ U`. -/

/- Clause (10): fibrewise isomorphism classes form a covariant functor, independent
of the choice of pushforward; a cofibered morphism induces a natural transformation. -/

variable {X Y : CofiberedCategoryOver.Groupoids.{u, v, uF, vF} C} (φ : X ⟶ Y)

/- Clause (11): discrete groupoids realize set-valued functors as categories cofibered
in sets; this embedding is fully faithful, identifying the functors and their morphisms. -/

/- Clause (12): `underline U = Mor_C(U,-)` is the covariant representable;
`coyoneda` embeds `Cᵒᵖ` fully faithfully, taking `f : U ⟶ V` to `underline V ⟶ underline U`. -/
#check (CategoryTheory.coyoneda : Cᵒᵖ ⥤ C ⥤ Type v)
#check (CategoryTheory.Coyoneda.fullyFaithful :
  (coyoneda : Cᵒᵖ ⥤ C ⥤ Type v).FullyFaithful)

section TwoFibreProducts
variable {X Y S : CofiberedCategoryOver.Groupoids.{u, v, max w (max u (max v vB)), max v vB} C}
variable (φ : X ⟶ S) (ψ : Y ⟶ S)
/- Clause (13): two-fibre products are the explicit based pseudo-pullbacks, including
their projections, comparison isomorphism, and universal property. -/

end TwoFibreProducts

/- Clause (14): the product is the two-fibre product over the identity cofibered category. -/

/- Clause (15): restriction to a full base subcategory is the full subcategory on objects
lying over it, with the induced projection remaining cofibered in groupoids. -/
variable (X : CofiberedCategoryOver.Groupoids.{u, v, uF, vF} C) (P : ObjectProperty C)

end CategoryTheory

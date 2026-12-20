/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Sites.Cech.Total
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Bifunctor
public import ReasLib.Algebra.Homology.Embedding.Bifunctor
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.Algebra.Homology.Bifunctor
public import Mathlib.Algebra.Homology.Monoidal
public import ReasLib.AlgebraicTopology.SimplexCategory.FrontBack
public import ReasLib.Algebra.Homology.ComplexShapeSigns.Nat
import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 07MB

# Heterogeneous Cech row comparisons

This leaf keeps the coefficient bifunctor explicit.  In particular, the two input coefficient
categories may have different universes, so a module specialization can use
`ModuleCat.TensorProduct.functor` instead of a same-universe monoidal structure.  The row map is
concrete; only its naturality and chain-compatibility laws are deferred at the statement stage.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ComplexShape HomologicalComplex
open Opposite
open scoped Simplicial

noncomputable section

universe w uA vA uB vB uD vD v u

namespace CategoryTheory.Cech.Bifunctor

variable {C : Type u} [Category.{v} C]
variable {A : Type uA} [Category.{vA} A]
variable {B : Type uB} [Category.{vB} B]
variable {D : Type uD} [Category.{vD} D]
variable {T : A ⥤ B ⥤ D}
variable {F : Cᵒᵖ ⥤ A} {G : Cᵒᵖ ⥤ B}

/-! ### Pointwise coefficient bifunctors -/

/-- The curried bifunctor obtained by applying a coefficient bifunctor pointwise to presheaves. -/
@[stacks 07MB "pointwise coefficient bifunctor on presheaf categories"]
abbrev pointwiseFunctor (T : A ⥤ B ⥤ D) :
    (Cᵒᵖ ⥤ A) ⥤ (Cᵒᵖ ⥤ B) ⥤ Cᵒᵖ ⥤ D :=
  Functor.PointwiseBifunctor.functor T

/-- The pointwise object of a curried coefficient bifunctor. -/
@[stacks 07MB "pointwise coefficient bifunctor on presheaves"]
abbrev pointwiseObj (T : A ⥤ B ⥤ D) (F : Cᵒᵖ ⥤ A) (G : Cᵒᵖ ⥤ B) : Cᵒᵖ ⥤ D :=
  ((pointwiseFunctor T).obj F).obj G

/-- The pointwise presheaf morphism induced by morphisms in both coefficient variables. -/
@[stacks 07MB "pointwise coefficient bifunctor map on presheaves"]
abbrev pointwiseMap (T : A ⥤ B ⥤ D) {F F' : Cᵒᵖ ⥤ A} {G G' : Cᵒᵖ ⥤ B}
    (f : F ⟶ F') (g : G ⟶ G') : pointwiseObj T F G ⟶ pointwiseObj T F' G' :=
  Functor.PointwiseBifunctor.map T f g

section Cosimplicial

variable [HasProducts.{w} A] [HasProducts.{w} B] [HasProducts.{w} D]

end Cosimplicial

section Row

variable (E : SimplicialObject (FormalCoproduct.{w} C))
variable [Preadditive A] [HasProducts.{w} A]
variable [Preadditive B] [HasProducts.{w} B]
variable [Preadditive D] [HasProducts.{w} D] [HasCoproducts D]

end Row

section Family

variable [HasFiniteProducts C] {ι : Type w}
variable [Preadditive A] [HasProducts.{w} A]
variable [Preadditive B] [HasProducts.{w} B]
variable [Preadditive D] [HasProducts.{w} D] [HasCoproducts D]

end Family

section IntegerRow

open Total

variable [HasFiniteProducts C] {ι : Type w}
variable [Preadditive A] [HasZeroObject A] [HasProducts.{w} A]
variable [Preadditive B] [HasZeroObject B] [HasProducts.{w} B]
variable [Preadditive D] [HasZeroObject D] [HasProducts.{w} D] [HasCoproducts D]

end IntegerRow

end CategoryTheory.Cech.Bifunctor

end

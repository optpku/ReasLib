/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Algebra.Shrink
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.ObjectProperty.Over.Basic

/-!
# Etale commutative algebras over a fixed target

This leaf owns the category of etale commutative `R`-algebras equipped with an
`R`-algebra map to a fixed target.  It is independent of a chosen prime,
residue field, or henselization.

@stack 04GV
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open scoped TensorProduct

universe u v

namespace CommAlgCat.Over.Etale

/-- The object property on `Over (CommAlgCat.of R T)` selecting the algebras
that are etale over `R`. -/
@[stacks 04GV "etale algebras over a target"]
abbrev property (R : Type u) [CommRing R]
    (T : Type v) [CommRing T] [Algebra R T] :
    ObjectProperty (CategoryTheory.Over (CommAlgCat.of R T)) :=
  fun A => RingHom.Etale (algebraMap R A.left)

/-- The category of etale `R`-algebras equipped with a map to the target
`R`-algebra `T`. -/
@[stacks 04GV "pointed etale algebra category"]
abbrev category (R : Type u) [CommRing R]
    (T : Type v) [CommRing T] [Algebra R T] :=
  (property R T).FullSubcategory

/-- The diagram of etale `R`-algebras over `T`, after forgetting their maps to
`T`. -/
@[stacks 04GV "pointed etale algebra diagram"]
abbrev diagram (R : Type u) [CommRing R]
    (T : Type v) [CommRing T] [Algebra R T] :=
  CategoryTheory.ObjectProperty.Over.forgetDiagram (property R T)

/-- The canonical cocone from etale `R`-algebras over `T` to `T`. -/
@[stacks 04GV "pointed etale algebra cocone"]
abbrev cocone (R : Type u) [CommRing R]
    (T : Type v) [CommRing T] [Algebra R T] :=
  CategoryTheory.ObjectProperty.Over.forgetCocone (property R T)

section Witnesses

variable {R : Type u} [CommRing R]
variable {T : Type v} [CommRing T] [Algebra R T]

/-- The base algebra, transported to the carrier universe of the pointed category.
The size premise is needed only to supply this nonempty object. -/
@[stacks 04GV "base pointed etale algebra"]
noncomputable def base (R : Type u) [CommRing R]
    (T : Type v) [CommRing T] [Algebra R T] [Small.{v} R] : category R T where
  obj := Over.mk (CommAlgCat.ofHom
    ((Algebra.ofId R T).comp (Shrink.algEquiv R R).toAlgHom))
  property := by
    exact RingHom.Etale.of_bijective (Shrink.algEquiv R R).symm.bijective

/-- The tensor product of two pointed etale algebras, pointed by multiplying
their two images in the common target. -/
@[stacks 04GV "tensor product of pointed etale algebras"]
noncomputable def tensorObj (A B : category R T) : category R T where
  obj := Over.mk (CommAlgCat.ofHom
    (Algebra.TensorProduct.lift A.obj.hom.hom B.obj.hom.hom
      (fun _ _ ↦ Commute.all _ _)))
  property := by
    letI : Algebra.Etale R A.obj.left := (RingHom.etale_algebraMap).mp A.property
    letI : Algebra.Etale R B.obj.left := (RingHom.etale_algebraMap).mp B.property
    exact (RingHom.etale_algebraMap).mpr
      (Algebra.Etale.comp R A.obj.left (A.obj.left ⊗[R] B.obj.left))

/-- The ideal enforcing equality of two parallel pointed algebra maps. -/
def coequalizerIdeal {A B : category R T} (f g : A ⟶ B) : Ideal B.obj.left :=
  Ideal.span (Set.range fun a : A.obj.left ↦ f.hom.left.hom a - g.hom.left.hom a)

/-- The base point is the structural algebra map after undoing the universe transport. -/
@[simp]
theorem base_hom_apply [Small.{v} R] (r : Shrink.{v} R) :
    (base R T).obj.hom.hom r = algebraMap R T (Shrink.algEquiv R R r) := rfl

/-- The tensor point sends a pure tensor to the product of its two images. -/
@[simp]
theorem tensorObj_hom_tmul (A B : category R T) (a : A.obj.left) (b : B.obj.left) :
    (tensorObj A B).obj.hom.hom (a ⊗ₜ[R] b) = A.obj.hom.hom a * B.obj.hom.hom b := rfl

end Witnesses

end CommAlgCat.Over.Etale

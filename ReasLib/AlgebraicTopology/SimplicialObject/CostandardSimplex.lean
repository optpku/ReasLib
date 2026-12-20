/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplexCategory.Truncated.Finite
public import ReasLib.CategoryTheory.Functor.IndexedProduct.Coyoneda
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 017M

# Costandard simplices and truncation

The costandard simplex represented by `d : SimplexCategory` is the canonical covariant
representable `coyoneda.obj (op d)`.  This module records how such a representable and its
coyoneda-indexed products restrict to a truncated simplex category.
-/

@[expose] public section

open CategoryTheory.Limits Opposite
open scoped Simplicial SimplexCategory.Truncated

noncomputable section

universe v u

namespace CategoryTheory.CosimplicialObject.Truncated

namespace coyoneda

/-- Bundle a morphism of underlying simplices as a morphism in the truncated simplex
category. -/
@[stacks 017M "truncated costandard indexing map"]
def objEquiv.forward {k : ℕ} (d Δ : SimplexCategory.Truncated k)
    (f : (coyoneda.obj (op d.obj)).obj Δ.obj) :
    (coyoneda.obj (op d)).obj Δ :=
  (ObjectProperty.fullyFaithfulι _).homEquiv.symm f

/-- Forget a morphism in the truncated simplex category to its underlying simplex map. -/
@[stacks 017M "truncated costandard indexing inverse"]
def objEquiv.inverse {k : ℕ} (d Δ : SimplexCategory.Truncated k)
    (f : (coyoneda.obj (op d)).obj Δ) :
    (coyoneda.obj (op d.obj)).obj Δ.obj :=
  (ObjectProperty.fullyFaithfulι _).homEquiv f

/-- Restricting the costandard simplex represented by the underlying simplex of `d` gives,
degreewise, the covariant representable of `d` in the full truncated simplex category. -/
@[stacks 017M "truncated costandard indexing equivalence"]
def objEquiv {k : ℕ} (d Δ : SimplexCategory.Truncated k) :
    (coyoneda.obj (op d.obj)).obj Δ.obj ≃ (coyoneda.obj (op d)).obj Δ :=
  (ObjectProperty.fullyFaithfulι _).homEquiv.symm

end coyoneda

end CategoryTheory.CosimplicialObject.Truncated

namespace CategoryTheory.SimplicialObject.Truncated

variable {C : Type u} [Category.{v} C]

namespace coyoneda

namespace truncation

/-- Restricting a coyoneda-indexed product along the truncated simplex inclusion supplies the
corresponding indexed product over the truncated representable.  Thus downstream comparison
maps only need the untruncated existence owner; the truncated owner is inferred canonically. -/
@[stacks 017M "indexed products over a truncated costandard simplex"]
instance (priority := 40) hasIndexedProd {k : ℕ}
    (d : SimplexCategory.Truncated k) (V : SimplicialObject C)
    [Functor.HasIndexedProd (coyoneda.obj (op d.obj)) V] :
    Functor.HasIndexedProd (coyoneda.obj (op d))
      ((SimplicialObject.truncation k).obj V) :=
  ⟨fun Δ ↦
    @hasProduct_of_equiv_of_iso _ _ _ _
      (fun _ : (coyoneda.obj (op d.obj)).obj Δ.obj ↦ V.obj (op Δ.obj))
      (fun _ : (coyoneda.obj (op d)).obj Δ ↦ V.obj (op Δ.obj))
      (Functor.HasIndexedProd.hasProduct
        (U := coyoneda.obj (op d.obj)) (V := V) Δ.obj)
      (CosimplicialObject.Truncated.coyoneda.objEquiv d Δ).symm
      (fun _ ↦ Iso.refl _)⟩

/-- The constant-valued form of `truncation.hasIndexedProd`.  This bridge exposes the
mathematical equality between restricting a constant simplicial object and the constant
truncated simplicial object to typeclass search. -/
@[stacks 017M "constant indexed products over a truncated costandard simplex"]
instance (priority := 40) constHasIndexedProd {k : ℕ}
    (d : SimplexCategory.Truncated k) (X : C)
    [Functor.HasIndexedProd (coyoneda.obj (op d.obj))
      ((Functor.const SimplexCategoryᵒᵖ).obj X)] :
    Functor.HasIndexedProd (coyoneda.obj (op d))
      ((Functor.const (SimplexCategory.Truncated k)ᵒᵖ).obj X) :=
  ⟨fun Δ ↦
    (hasIndexedProd d ((Functor.const SimplexCategoryᵒᵖ).obj X)).hasProduct Δ⟩

end truncation

section Comparison

variable {k : ℕ} (d : SimplexCategory.Truncated k) (X : C)
variable
  [Functor.HasIndexedProd (coyoneda.obj (op d.obj))
    ((Functor.const SimplexCategoryᵒᵖ).obj X)]

end Comparison

section HomEquiv

variable {k : ℕ} {d : SimplexCategory.Truncated k} {X : C}
variable
  [Functor.HasIndexedProd (coyoneda.obj (op d.obj))
    ((Functor.const SimplexCategoryᵒᵖ).obj X)]

end HomEquiv

section HomEquivFormula

variable {k : ℕ} (d : SimplexCategory.Truncated k) {X : C}
variable
  [Functor.HasIndexedProd (coyoneda.obj (op d.obj))
    ((Functor.const SimplexCategoryᵒᵖ).obj X)]

end HomEquivFormula

section HomEquivPostcomp

variable {k : ℕ} (d : SimplexCategory.Truncated k) {X Y : C}
variable
  [Functor.HasIndexedProd (coyoneda.obj (op d.obj))
    ((Functor.const SimplexCategoryᵒᵖ).obj X)]
  [Functor.HasIndexedProd (coyoneda.obj (op d.obj))
    ((Functor.const SimplexCategoryᵒᵖ).obj Y)]

end HomEquivPostcomp

end coyoneda

end CategoryTheory.SimplicialObject.Truncated

namespace CategoryTheory

section SpecializationChecks

variable {C : Type u} [Category.{v} C] {k : ℕ}
variable (d : SimplexCategory.Truncated k) (X : C)
variable (W : SimplicialObject.Truncated C k)

section FiniteProducts

variable [HasFiniteProducts C]

-- The source-facing Chap14 hypothesis supplies both exact indexed products automatically.

end FiniteProducts

section PositivePowers

variable [HasPositivePowers X]

-- Positive powers suffice because both representable indexing functors are finite and nonempty.

end PositivePowers

end SpecializationChecks

end CategoryTheory

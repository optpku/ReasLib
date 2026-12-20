/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite truncated simplex indexing categories

This module owns the finiteness data for truncated simplex categories and for the
structured and costructured arrow categories that compute their pointwise Kan extensions.
It is independent of a coefficient category and can be imported by both skeleton and
coskeleton constructions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

noncomputable section

universe u v

namespace SimplexCategory

/-- Every two simplices admit a morphism, witnessed by a constant monotone map. -/
@[stacks 017M "nonempty simplex-category Hom-types"]
instance homNonempty (X Y : SimplexCategory) : Nonempty (X ⟶ Y) :=
  ⟨SimplexCategory.const X Y 0⟩

/-- Hom-types in the opposite simplex category are finite. -/
@[stacks 0183 "finite Hom-types in the opposite simplex category"]
instance opHomFinite (X Y : SimplexCategoryᵒᵖ) : Finite (X ⟶ Y) :=
  Finite.of_equiv (Y.unop ⟶ X.unop) Quiver.Hom.opEquiv

namespace Truncated

/-- Every two objects of a fixed truncated simplex category admit a morphism. -/
@[stacks 017M "nonempty truncated simplex-category Hom-types"]
instance homNonempty {m : ℕ} (X Y : SimplexCategory.Truncated m) : Nonempty (X ⟶ Y) :=
  ⟨ObjectProperty.homMk (SimplexCategory.const X.obj Y.obj 0)⟩

/-- The degree-`n` matching category for the `m`-coskeleton. -/
@[stacks 0183 "matching indexing category"]
abbrev matchingIndex (m n : ℕ) : Type :=
  StructuredArrow (op ⦋n⦌) (inclusion m).op

/-- Send an enumerating finite index to the corresponding truncated simplex object. -/
@[stacks 0183 "truncated simplex object enumeration map"]
def objEquiv.forward {m : ℕ} (i : Fin (m + 1)) : SimplexCategory.Truncated m :=
  ⟨SimplexCategory.mk i.1, Nat.le_of_lt_succ i.2⟩

/-- Recover the finite index of a truncated simplex object from its length. -/
@[stacks 0183 "truncated simplex object enumeration inverse"]
def objEquiv.inverse {m : ℕ} (X : SimplexCategory.Truncated m) : Fin (m + 1) :=
  ⟨X.obj.len, Nat.lt_succ_iff.mpr X.property⟩

/-- Hom-types in a truncated simplex category are finite. -/
@[stacks 0183 "finite Hom-types in a truncated simplex category"]
instance homFinite {m : ℕ} (X Y : SimplexCategory.Truncated m) : Finite (X ⟶ Y) := by
  refine Finite.of_injective (fun f => f.hom) ?_
  intro f g h
  exact ObjectProperty.hom_ext _ h

namespace matchingIndex

/-- Build a matching-index object from its truncated target and structure map. -/
@[stacks 0183 "matching indexing object constructor"]
def objEquiv.forward {m n : ℕ}
    (p : Σ X : (SimplexCategory.Truncated m)ᵒᵖ,
      (op ⦋n⦌ ⟶ (inclusion m).op.obj X)) : matchingIndex m n :=
  StructuredArrow.mk p.2

/-- Extract the truncated target and structure map of a matching-index object. -/
@[stacks 0183 "matching indexing object coordinates"]
def objEquiv.inverse {m n : ℕ} (A : matchingIndex m n) :
    Σ X : (SimplexCategory.Truncated m)ᵒᵖ,
      (op ⦋n⦌ ⟶ (inclusion m).op.obj X) :=
  ⟨A.right, A.hom⟩

end matchingIndex

namespace inclusion

namespace costructuredArrow

/-- Build a skeleton costructured-arrow object from its truncated source and structure map. -/
@[stacks 018N "skeleton costructured-arrow object constructor"]
def objEquiv.forward {m : ℕ} {Δ : SimplexCategory}
    (p : Σ X : (SimplexCategory.Truncated m)ᵒᵖ,
      ((inclusion m).op.obj X ⟶ op Δ)) :
    CostructuredArrow (inclusion m).op (op Δ) :=
  CostructuredArrow.mk p.2

/-- Extract the truncated source and structure map of a skeleton costructured-arrow object. -/
@[stacks 018N "skeleton costructured-arrow object coordinates"]
def objEquiv.inverse {m : ℕ} {Δ : SimplexCategory}
    (A : CostructuredArrow (inclusion m).op (op Δ)) :
    Σ X : (SimplexCategory.Truncated m)ᵒᵖ,
      ((inclusion m).op.obj X ⟶ op Δ) :=
  ⟨A.left, A.hom⟩

end costructuredArrow
end inclusion

end Truncated

end SimplexCategory

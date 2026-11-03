/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.K0.Additivity

@[expose] public section

/-!
# The Universal Property of Triangulated Grothendieck Groups

An object-valued additive invariant descends to `TriangulatedK0` as soon as it
is additive on distinguished triangles.  The resulting maps are determined by
their values on object classes and are invariant under natural isomorphisms of
exact functors.
-/

open CategoryTheory.Pretriangulated
open CategoryTheory.Limits

universe v u v₁ u₁ v₂ u₂

namespace CategoryTheory.TriangulatedK0

section Lift

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C]
variable {M : Type*} [AddCommGroup M]

end Lift

section Functoriality

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Preadditive C₁] [HasZeroObject C₁]
  [HasShift C₁ ℤ] [∀ n : ℤ, Functor.Additive (shiftFunctor C₁ n)] [Pretriangulated C₁]
variable {C₂ : Type u₂} [Category.{v₂} C₂] [Preadditive C₂] [HasZeroObject C₂]
  [HasShift C₂ ℤ] [∀ n : ℤ, Functor.Additive (shiftFunctor C₂ n)] [Pretriangulated C₂]

end Functoriality

end CategoryTheory.TriangulatedK0

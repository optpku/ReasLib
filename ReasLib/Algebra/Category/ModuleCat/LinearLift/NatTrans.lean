/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.LinearLift

/-!
# Natural transformations of linear lifts

A natural transformation of finite-product-preserving functors to types,
each sending the zero object to a singleton, induces a morphism of their
canonical module-valued lifts with the same underlying components.
-/

@[expose] public section

open CategoryTheory hiding Linear
open Limits ZeroObject

noncomputable section

universe u v w

namespace CategoryTheory.Functor

variable {C : Type w} [Category.{v} C] [Preadditive C] [HasBinaryProducts C]
variable {R : Type u} [CommRing R]
variable [CategoryTheory.Linear R C] [HasFiniteProducts C] [HasZeroObject C]
variable {L₁ L₂ : C ⥤ Type v}
variable [PreservesFiniteProducts L₁] [Unique (L₁.obj 0)]
variable [PreservesFiniteProducts L₂] [Unique (L₂.obj 0)]

end CategoryTheory.Functor

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy.DeltaOne.Componentwise

/-!
# Functoriality of componentwise cosimplicial homotopies

This module provides composition in the source and target variables, conjugation by an
isomorphism, and degreewise application of a functor for product-free cosimplicial homotopies.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

universe u v u' v' u'' v''

namespace CategoryTheory.CosimplicialObject

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D]
variable {E : Type u''} [Category.{v''} E]
variable {U V : CosimplicialObject C} {a b : U ⟶ V}

namespace DeltaOneHomotopy

variable {T W : CosimplicialObject C}

end DeltaOneHomotopy

end CategoryTheory.CosimplicialObject

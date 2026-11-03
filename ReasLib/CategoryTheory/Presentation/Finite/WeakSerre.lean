/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import ReasLib.CategoryTheory.Presentation.Finite

/-!
# Weak Serre classes from finite generator presentations

The standard presentation argument reduces closure under arbitrary kernels to kernels of maps
between finite coproducts of generators.  Together with cokernel and extension closure this gives
a reusable weak-Serre criterion.
-/

@[expose] public section

open CategoryTheory.Limits

universe u₂ v₂ u₁ v₁

namespace CategoryTheory.Functor.FiniteCokernelPresentation.HasKernels

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasFiniteCoproducts D]
variable {G : C ⥤ D} {B : Set C}

end CategoryTheory.Functor.FiniteCokernelPresentation.HasKernels

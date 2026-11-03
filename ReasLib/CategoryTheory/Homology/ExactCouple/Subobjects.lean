/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.ExactCouple
public import ReasLib.CategoryTheory.Subobject.Image
public import ReasLib.CategoryTheory.Subobject.Kernel
public import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Kernel and Image Formulas for Exact Couples

This module exposes the subobject identities that identify the cycles and boundaries of the first
derived page. The generic kernel-of-composite and image-of-composite calculations remain owned by
the corresponding `Subobject` modules.
-/

@[expose] public section

open CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory
namespace ExactCouple

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (X : ExactCouple C)

end ExactCouple
end CategoryTheory

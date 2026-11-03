/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.ObjectProperty.Retract.InverseImage

@[expose] public section

/-!
# The Object Property of Being Zero

The canonical object property `IsZero` is invariant under isomorphisms, retracts, shifts, and
distinguished triangles.  Together with inverse-image instances, these facts make the kernel of
a functor inherit the corresponding closure structure automatically.
-/

universe v u

namespace CategoryTheory.ObjectProperty

open Limits Pretriangulated

end CategoryTheory.ObjectProperty

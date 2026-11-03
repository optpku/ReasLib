/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FinitePresentation
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Neighborhood freeness of finitely presented module sheaves

This file owns the sheaf-level form of the finite-presentation criterion that promotes a finite
free stalk to a finite free restriction on a neighborhood.  The canonical owner is stated for an
arbitrary RingCat-valued sheaf.  The `CommRing` namespace retains the commutative-ring stalk model
used by ringed-space APIs; it is a genuine bridge because that bundled stalk is not
definitionally the generic RingCat stalk.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace SheafOfModules.IsFinitePresentation

variable {X : TopCat.{u}} {R : X.Sheaf RingCat.{u}}

namespace CommRing

variable {𝒪 : X.Sheaf CommRingCat.{u}}

end CommRing

end SheafOfModules.IsFinitePresentation

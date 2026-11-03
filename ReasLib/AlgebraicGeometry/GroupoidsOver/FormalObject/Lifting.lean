/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Functor.Category
public import ReasLib.AlgebraicGeometry.GroupoidsOver.FormallySmoothOnObjects
public import ReasLib.AlgebraicGeometry.FormalSpace.AdicDiagram
public import ReasLib.RingTheory.Completion.LocalRing

/-!
# Lifting maximal-adic systems in groupoid fibrations

Formal smoothness on objects extends a specified residue-field lift to a
compatible system over the maximal-adic quotient diagram.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped Bicategory

universe u

namespace AlgebraicGeometry.GroupoidsOver.FormalObject

end AlgebraicGeometry.GroupoidsOver.FormalObject

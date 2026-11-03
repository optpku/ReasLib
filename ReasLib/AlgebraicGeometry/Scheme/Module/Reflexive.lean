/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Reflexive module sheaves

This file defines the dual and reflexive hull of a module sheaf using the internal Hom into the
monoidal unit. It also provides the canonical map from a module sheaf to its double dual and the
predicate that this map is an isomorphism.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

section

variable {X : Scheme.{u}}

end

end AlgebraicGeometry.Scheme.Modules

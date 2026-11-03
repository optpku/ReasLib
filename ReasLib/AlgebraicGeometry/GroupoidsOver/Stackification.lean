/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Stackification.LocalEquivalence

/-!
# Stackification over the big fppf site with original-universe Hom types

Actual small local Hom codes retain the standard `GroupoidsOver S` universe.
The original fibred projection supplies its cleavage internally.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.Stackification

variable {S : Scheme.{u}} {X : Type (u + 1)} [Category.{u} X]

end AlgebraicGeometry.GroupoidsOver.Stackification

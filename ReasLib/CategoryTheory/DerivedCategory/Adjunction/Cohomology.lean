/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Adjunction.IsomorphismProperty
public import ReasLib.CategoryTheory.DerivedCategory.Bounded.Devissage
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Cohomological detection for adjunctions on derived categories

For a triangulated left adjoint, the unit- and counit-isomorphism properties are retract-stable
triangulated object properties.  The bounded devissage API therefore detects either property on
the degree-zero singles of cohomology objects.
-/

open ComplexShape

noncomputable section

universe wA wB vA vB uA uB

namespace CategoryTheory.Adjunction

variable {A : Type uA} {B : Type uB}
variable [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
variable [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]
variable {F : DerivedCategory B ⥤ DerivedCategory A}
variable {G : DerivedCategory A ⥤ DerivedCategory B}
variable (adj : F ⊣ G)

end CategoryTheory.Adjunction

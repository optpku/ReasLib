/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowMotive
public import ReasLib.CategoryTheory.Idempotents.Karoubi.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Point

/-!
# Imports for the monoidal structure on Chow motives

This module re-exports the Karoubi-envelope model of Chow motives and the
construction that lifts a symmetric monoidal structure to a Karoubi envelope.
It also exports the chosen spectrum of the base field as the terminal scheme
over that field.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Idempotents
open scoped CategoryTheory.MonoidalCategory

universe w v u

variable (k : Type u) [Field k]
variable (GradedCorrespondence : Type u → Type v)
variable [Category.{w} (GradedCorrespondence k)]
variable [MonoidalCategory (GradedCorrespondence k)]
variable [SymmetricCategory (GradedCorrespondence k)]
variable (gradedObject : AlgebraicGeometry.SchemeOverField k → ℤ → GradedCorrespondence k)

namespace ChowMotive

end ChowMotive

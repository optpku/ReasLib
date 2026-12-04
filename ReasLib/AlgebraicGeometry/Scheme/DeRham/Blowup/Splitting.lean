/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Blowup.Triangle

/-!
# Imports for de Rham blowup splittings

This module re-exports the de Rham blowup triangle interface. The available constructions
include relative forms on blowups and comparison of composed derived direct images.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory RingedSite.Hom
open AlgebraicGeometry.Scheme.DeRham.Cohomology

universe u

namespace AlgebraicGeometry.IsBlowup.DeRham

variable {S X X' : Scheme.{u}}

end AlgebraicGeometry.IsBlowup.DeRham

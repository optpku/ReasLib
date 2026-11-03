/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Basic

/-!
# Existence of Cartan--Eilenberg resolutions

This leaf records the reusable existence interface separately from any particular staircase
construction.  The lower-bound form is useful to inductive constructions, while the bundled
bounded-below form is the ordinary downstream entry point.
-/

@[expose] public section

open CategoryTheory ComplexShape

universe v u

namespace CochainComplex.CartanEilenbergResolution

variable {A : Type u} [Category.{v} A] [Abelian A] [EnoughInjectives A]

end CochainComplex.CartanEilenbergResolution

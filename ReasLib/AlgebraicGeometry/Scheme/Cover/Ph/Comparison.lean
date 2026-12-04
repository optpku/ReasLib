/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fppf.FiniteRefinement
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Ph

/-!
# Imports for comparing fppf and ph coverings

This module reexports the finite-refinement development for fppf covers and the
proper-surjective presentations used for `ph` coverings. A standard `ph` covering of an
affine scheme consists of a proper surjection together with a finite affine-open cover of
its source.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u v

variable {T : Scheme.{u}} {ι : Type v}


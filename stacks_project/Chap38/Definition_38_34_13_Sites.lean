/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.H.ChosenPresentation.Affine

/-!
# Compatibility checks for big h sites over a scheme

This module preserves the historical import path for the chosen big h-site
and affine big h-site constructions.
-/

@[expose] public section

open CategoryTheory

universe u v

variable {P : Precoverage AlgebraicGeometry.Scheme.{u}}


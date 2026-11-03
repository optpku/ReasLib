/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.ClosedImmersion
import StacksCheckRecall

/-!
# Lemma 67.14.3

Exceptional inverse image for quasi-coherent modules along a closed immersion
of algebraic spaces.

@stack 04CL
-/

@[expose] public section

open CategoryTheory

universe u

/- Lemma 67.14.3: for a closed immersion of algebraic spaces, pushforward on
quasi-coherent modules admits an exceptional inverse image as a right adjoint. -/


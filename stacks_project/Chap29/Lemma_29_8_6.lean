/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiCompact.GenericPointAvoidance
import StacksCheckRecall

/-!
# Lemma 29.8.6

A quasi-compact morphism misses an open neighbourhood of any irreducible-component generic point
that is not in its image.

@stack 02NE
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

/- Lemma 29.8.6
A quasi-compact morphism misses an open neighbourhood of any irreducible-component generic point
that is not in its image.
-/


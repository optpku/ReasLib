/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Relative.Fiber
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 36.35.13: for a flat, locally finitely presented morphism `f : X ⟶ S` and a
pseudo-coherent derived `𝒪_X`-module `E`, relative perfectness is equivalent to local
boundedness below of `E` and of its derived pullback to every scheme-theoretic fiber. -/


/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.CohenMacaulay
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.RingedSpace.ModuleDerived

universe u

/- Lemma 48.23.3: for a flat morphism `f : X ⟶ Y` in `FiniteTypeSeparatedOver S`,
the morphism is Cohen–Macaulay at `x` if and only if the compactification model
of `f⁺!𝒪_Y` is concentrated in one degree on an open neighborhood of `x`. -/


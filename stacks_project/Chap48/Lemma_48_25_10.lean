/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.Gorenstein

@[expose] public section

open AlgebraicGeometry CategoryTheory Scheme.Hom TopologicalSpace
open AlgebraicGeometry.Scheme
open Scheme.Compactification
open AlgebraicGeometry.Scheme.Compactification.Of
open AlgebraicGeometry.Scheme.Compactification.Of.UpperShriek

noncomputable section

universe u

/- Lemma 48.25.10 (1): For a flat morphism `f : X ⟶ Y` in
`FiniteTypeSeparatedOver S`, the morphism is Gorenstein at `x` if and only if
the compactification model of `f⁺!𝒪_Y` is locally shifted invertible on some
open neighbourhood of `x`. -/

/- Lemma 48.25.10 (2): For a flat morphism in `FiniteTypeSeparatedOver S`, the
Gorenstein locus is open. -/


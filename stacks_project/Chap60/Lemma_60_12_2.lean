/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Differentials.DividedPower
import StacksCheckRecall
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open KaehlerDifferential.DeRham
open DividedPowerScheme.RelativeDifferentials
open scoped AlgebraicGeometry RelativeDerivation

universe u

/- Lemma 60.12.2 (1): the divided-power differential quotient is a quasi-coherent
`𝒪_T`-module. -/

/- Lemma 60.12.2 (2): on affine opens `W ⊆ T` mapping into `V ⊆ S`, the sections of the
divided-power differential quotient are canonically identified with the ring-level module
`dividedPowerDifferential` of the induced map on section rings. -/


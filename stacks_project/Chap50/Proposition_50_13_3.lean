/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.LerayHirsch.Absolute
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open RingedSite.Hom
open AlgebraicGeometry.Scheme.DeRham
open AlgebraicGeometry.Scheme.DeRham.LerayHirsch
open scoped MonoidalCategory TensorProduct

universe u

/- Proposition 50.13.3 (1): absolute de Rham classes forming a basis on every residue fiber
give an isomorphism from the finite biproduct of negatively shifted de Rham complexes to the
derived pushforward. -/

/- Proposition 50.13.3 (2): in every degree, the cup-product map from the shifted de Rham
cohomology of `Y/S` to the scalar-restricted de Rham cohomology of `X/S` is an isomorphism. -/


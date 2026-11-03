/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.AffineLine
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.StructuredArrow
open DerivedCategory.Plus.CohomologyIn
open RingedSpace
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Compactification
open AlgebraicGeometry.Scheme.Compactification.Of
open AlgebraicGeometry.Scheme.DerivedQCoh.Flat
open AlgebraicGeometry.Scheme.FiniteTypeSeparatedOver

noncomputable section

universe u

/- Lemma 48.17.3: for the projection from the affine line over `Y` to `Y`, any valid
bounded-below upper-shriek model is noncanonically naturally isomorphic to bounded-below
derived pullback followed by the shift `[1]`. -/


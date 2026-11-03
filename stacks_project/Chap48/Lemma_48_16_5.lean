/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.ProjectionFormula
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.DerivedCategory
open CategoryTheory.MonoidalCategory
open DerivedCategory.TStructure
open RingedSpace.ModuleDerived.KFlat
open RingedSite.Hom.DerivedAdjunction

noncomputable section

universe u

open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Compactification
open AlgebraicGeometry.Scheme.Compactification.Of

/- Lemma 48.16.5 (1): the canonical maps
`Lf^*K ⊗ᴸ f⁺!𝒪_Y ⟶ f⁺!K` are functorial in bounded-below `K`. -/

/- Lemma 48.16.5 (2): for composable `f` and `g`, the canonical upper-shriek
projection-formula maps form the stated commutative square for every bounded-below `K`. -/


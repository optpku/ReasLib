/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Cohomology.Stalk
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.RingedSpace.ModuleDerived
open AlgebraicGeometry.RingedSpace.Module.Skyscraper
open CategoryTheory.DerivedCategory.Bounded.CohomologyIn
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe u

/- Lemma 57.11.4: for a bounded coherent derived module on a Noetherian scheme, vanishing
of all cohomology stalks above `b` is equivalent to vanishing of all morphisms to the
correspondingly shifted residue-field skyscraper sheaves. -/


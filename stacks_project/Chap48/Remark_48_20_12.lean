/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NormalizedDualizing.Finite
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.DerivedCategory
open DerivedCategory.Plus
open CohomologyIn
open SheafOfModules.RingedSite
open LocallyRingedSpace.Hom
open RingedSpace.ModuleDerived.KFlat
open Scheme
open Scheme.Hom

noncomputable section

universe u

/- Remark 48.20.12 -/

/- Remark 48.20.12 (2) -/


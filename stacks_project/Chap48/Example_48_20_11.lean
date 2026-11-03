/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NormalizedDualizing.Trace
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.DerivedCategory
open CategoryTheory.MonoidalClosed
open LocallyRingedSpace.Hom
open RingedSpace.ModuleDerived.KFlat
open RingedSite.Hom.DerivedAdjunction
open Scheme
open Scheme.Hom

noncomputable section

universe u

/- Example 48.20.11 -/


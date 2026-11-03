/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NormalizedDualizing.Trace
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.Affine.BoundedBelow
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.TraceComparison
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Finite morphisms and relatively normalized dualizing complexes

This module identifies the affine pushforward of a relatively normalized dualizing complex
along a finite morphism with derived internal Hom, and compares the normalized trace with
evaluation at one.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.DerivedCategory
open DerivedCategory.Plus
open CohomologyIn
open SheafOfModules.RingedSite
open LocallyRingedSpace.Hom
open RingedSpace.ModuleDerived.KFlat
open Scheme.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

end AlgebraicGeometry.Scheme.DerivedQCoh

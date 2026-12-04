/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion.Local
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Completion
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Intrinsic
public import ReasLib.RingTheory.CohenMacaulay.SerreCondition
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Noetherian.Open

/-!
# Local conditions for formal completion

This module re-exports coherent completion and the extension of the defining
ideal to stalks. It collects associated primes and Serre's regularity and depth
conditions, together with dualizing complexes and the Noetherian property of
open subschemes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open Set TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

end AlgebraicGeometry.Scheme.CoherentFormalModules

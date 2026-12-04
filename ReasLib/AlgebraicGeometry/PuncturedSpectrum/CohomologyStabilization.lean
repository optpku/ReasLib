/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.CohomologyComparison
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.CanonicalExistence
public import ReasLib.RingTheory.Depth
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Order.WithBotTop
public import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# Cohomology stabilization on punctured spectra

This module re-exports punctured-spectrum cohomology comparisons involving inverse limits
of cohomology of ideal-power quotients. It also brings together dualizing complexes
in derived categories, depth via regular sequences, Krull dimension, orders with
adjoined bottom and top elements, and adic completion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.PuncturedSpectrum

open Scheme Scheme.ModuleDerived.DerivedCompletion

end AlgebraicGeometry.PuncturedSpectrum

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Normal
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.Completion
public import ReasLib.AlgebraicGeometry.Scheme.Variety

/-!
# Geometric normality and normalization of models

This module re-exports geometric normality for schemes over a field and the theory
of varieties over a field. It also collects prerequisites on flat morphisms,
discrete valuation rings, and normalization and adic completion.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Normalization

end AlgebraicGeometry.Scheme.Normalization

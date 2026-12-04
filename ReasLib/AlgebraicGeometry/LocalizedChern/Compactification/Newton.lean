/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocalizedChern.Compactification
public import ReasLib.AlgebraicGeometry.BivariantClass.Cutoff.Basic
public import ReasLib.AlgebraicGeometry.BivariantClass.FiniteSum
public import ReasLib.AlgebraicGeometry.Scheme.Over.ClosedImmersion

/-!
# Bivariant operations for Newton polynomials via compactification

This module gathers the compactification setting for localized Chern classes,
bivariant finite sums, and the homogeneous cutoff interface for polynomial
expressions. The cutoff interface uses ambient classes below the cutoff and
relative classes at and above it. The module also re-exports the closed
immersion instance for morphisms of schemes over a base.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

end AlgebraicGeometry.LocalizedChern

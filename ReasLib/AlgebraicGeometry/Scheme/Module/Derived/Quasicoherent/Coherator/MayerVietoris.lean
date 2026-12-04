/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Coherator.Exact
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Coherator.Comparison

/-!
# Derived coherator tools for Mayer–Vietoris arguments

This module reexports the triangulated functor interface for the derived
coherator and the comparison tools for restricting to open subschemes and
applying derived pushforward.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

end AlgebraicGeometry.Scheme.DerivedQCoh

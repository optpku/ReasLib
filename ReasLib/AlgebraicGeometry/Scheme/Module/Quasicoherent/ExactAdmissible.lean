/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Admissible

/-!
# Exact functors in the quasi-coherent setting

This module re-exports the quasi-coherent module setting for linear functors
alongside the categorical interfaces for left and right exact functors. It also
makes available the underlying API for products and full subcategories.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.QCoh

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}

end AlgebraicGeometry.Scheme.QCoh

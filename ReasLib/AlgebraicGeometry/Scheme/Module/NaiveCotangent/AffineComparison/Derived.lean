/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent.AffineComparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Affine cotangent comparisons and derived categories

This module re-exports the maps from the polynomial presentation of a
section-ring map to the sections of the canonical sheaf presentation. It
also re-exports the homology and derived-category structures on module
sheaves on a scheme.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory ComplexShape HomologicalComplex
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.NaiveCotangent

end AlgebraicGeometry.Scheme.Hom.NaiveCotangent

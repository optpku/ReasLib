/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FundamentalGroup.Galois
public import ReasLib.FieldTheory.Galois.Closure
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup

/-!
# Galois actions and étale fundamental groups

This module re-exports the scheme Galois API and the field-theoretic
infrastructure for Galois closures. It also exports the categorical API for
recognizing fundamental groups of Galois categories.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme.GeometricPoint
open scoped FintypeCatDiscrete

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Etale

end AlgebraicGeometry.Scheme.Etale

end

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Algebra.IntermediateField
public import ReasLib.NumberTheory.Automorphic.RamifiedEigenform
public import ReasLib.RepresentationTheory.Matrix

/-!
# Ramified global Langlands existence for general linear groups
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory Matrix
open Finset TopologicalSpace
open scoped RestrictedProduct

universe u v

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]
variable (X : SchemeOverField k)
variable [Curve X] [Smooth X.hom]  [GeometricallyIrreducible X.hom]

variable [Finite k]
variable {p ℓ : ℕ} [Fact p.Prime] [CharP k p] [Fact ℓ.Prime]
variable [ConnectedSpace X.left]

end AlgebraicGeometry.SchemeOverField

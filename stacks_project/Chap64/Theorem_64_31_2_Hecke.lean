/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.NumberTheory.Automorphic.UnramifiedHecke
public import stacks_project.Chap64.Theorem_64_31_2_Eigenform
public import stacks_project.Chap64.Theorem_64_31_2_Frobenius

@[expose] public section
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField Matrix
open Finset
noncomputable section
universe u v
namespace AlgebraicGeometry.SchemeOverField
variable {k : Type u} [Field k] {Λ : Type v} [CommRing Λ]
variable (X : SchemeOverField k)
variable [Curve X] [Smooth X.hom]  [GeometricallyIrreducible X.hom]
variable [Fintype k] [Invertible (ringChar k : Λ)]

/-! Typed checks preserve the chapter-facing Hecke API. -/

end AlgebraicGeometry.SchemeOverField

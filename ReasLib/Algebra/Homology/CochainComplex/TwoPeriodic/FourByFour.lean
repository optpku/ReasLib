/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Determinant
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.ModuleEnd
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# A four-dimensional exact two-periodic complex

This file constructs a two-periodic complex from two sparse endomorphisms of a
four-dimensional vector space and states its determinant formula.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace CategoryTheory.TwoPeriodicEndomorphism.FourByFour

variable {k : Type u} [Field k]

/-- The endomorphism with unit entries `u₁` in position `(1, 0)` and `u₂` in
position `(3, 2)`. -/
def phi (u₁ u₂ : kˣ) : Module.End k (Fin 4 → k) :=
  Matrix.toLin' !![0, 0, 0, 0;
                   u₁, 0, 0, 0;
                   0, 0, 0, 0;
                   0, 0, u₂, 0]

/-- The endomorphism with unit entries `v₂` in position `(1, 2)` and `v₁` in
position `(3, 0)`. -/
def psi (v₁ v₂ : kˣ) : Module.End k (Fin 4 → k) :=
  Matrix.toLin' !![0, 0, 0, 0;
                   0, 0, v₂, 0;
                   0, 0, 0, 0;
                   v₁, 0, 0, 0]

end CategoryTheory.TwoPeriodicEndomorphism.FourByFour

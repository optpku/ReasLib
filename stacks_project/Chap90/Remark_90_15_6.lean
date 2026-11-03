/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject.Hull
import StacksCheckRecall

/-!
# Hulls in the classical and separable cases

A predeformation functor satisfying Schlessinger's conditions and having a
finite-dimensional tangent space admits a hull in the classical or separable case.
-/

@[expose] public section

open CategoryTheory

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

/- Remark 90.15.6: in the classical case, the Schlessinger hypotheses give a hull. -/


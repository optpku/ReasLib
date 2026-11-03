/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject.BijectiveDifferential
import StacksCheckRecall

/-!
# Versal formal objects with bijective differential

A predeformation category with a versal formal object whose differential is
bijective satisfies Schlessinger's conditions (S1) and (S2), and has
finite-dimensional tangent space.
-/

@[expose] public section

open CategoryTheory

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type (u + 1)} [Category.{u + 1} F]

/- Lemma 90.15.2: a versal formal object with bijective differential implies (S2). -/


/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.LinearAlgebra.QuotientByIdeal.Projective.Flat
public import ReasLib.RingTheory.AdicCompletion.Exactness.ShortComplex.Flat

/-!
# Sections of completed surjections with projective reduction

@stack 05D3

The short-complex splitting theorem and this map-level section theorem share
the same completion context but have different reusable interfaces.  Keeping
the section as its own owner lets projective-descent consumers use a linear map
without constructing a `ShortComplex` package.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v w

namespace AdicCompletion

variable {R : Type u} [CommRing R] (I : Ideal R)
variable {P : Type v} [AddCommGroup P] [Module R P]
variable {M : Type w} [AddCommGroup M] [Module R M]

end AdicCompletion

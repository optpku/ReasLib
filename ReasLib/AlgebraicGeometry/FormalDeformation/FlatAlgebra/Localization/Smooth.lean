/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Smooth.Locus
public import ReasLib.AlgebraicGeometry.FormalDeformation.FlatAlgebra.Localization
public import ReasLib.AlgebraicGeometry.FormalDeformation.FlatAlgebra.RimSchlessinger
public import ReasLib.AlgebraicGeometry.FormalDeformation.Smooth
public import ReasLib.AlgebraicGeometry.FormalDeformation.Differential

/-!
# Smoothness of localization of algebra deformations

Localization of a finite-type algebra over a field gives a smooth based functor
with bijective differential when the algebra is smooth on the vanishing locus
of every element of the multiplicative subset.
-/

@[expose] public section

open CategoryTheory
open Algebra
open PrimeSpectrum

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {P : Type u} [CommRing P] [Algebra k P]

namespace FlatAlgebraCat

end FlatAlgebraCat

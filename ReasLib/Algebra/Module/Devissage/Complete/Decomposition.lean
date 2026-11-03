/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.DirectSum.Module
public import ReasLib.Algebra.Module.Devissage.FinitePresentation
public import ReasLib.RingTheory.Flatness.FiberBasis.AtPrime
public import ReasLib.RingTheory.Flat.Projective.GeometricallyIntegral

/-!
# Decomposition from a complete module dévissage

This file records the decomposition obtained after a principal localization from a complete
module dévissage.
-/

@[expose] public section

open AlgebraicGeometry CommRingCat
open scoped DirectSum

universe u

namespace Module.Devissage.Complete

variable {R : Type u} [CommRing R]
variable {S : FGAlgCat.{u} R} [Algebra.FinitePresentation R S.obj]
variable {N : FGModuleCat.{u} S.obj} [Module R N] [IsScalarTower R S.obj N]
  [Module.FinitePresentation S.obj N] [Module.Flat R N]
variable {r : PrimeSpectrum R}

end Module.Devissage.Complete

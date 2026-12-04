/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.DirectSum.Module
public import ReasLib.Algebra.Module.Devissage.CompleteAt
public import ReasLib.Algebra.Module.Devissage.FinitePresentation
public import ReasLib.Algebra.Module.FinitePresentation.Exact
public import ReasLib.Algebra.Module.Projective.LocalRing
public import ReasLib.RingTheory.Flatness.FiberBasis

/-!
# Complete dévissage and flatness

This module brings together complete dévissages at a prime and the finite-presentation, projectivity,
and fiber-basis modules used to study flatness. A complete dévissage at a prime tracks compatible
primes through its stages, together with the support and residue-field extensions of the fibers.
-/

@[expose] public section

open scoped DirectSum

universe u

namespace Module.Devissage.CompleteAt

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {S : FGAlgCat.{u} R} [Algebra.FinitePresentation R S.obj]
variable {N : Type u} [AddCommGroup N] [Module S.obj N] [Module R N]
  [IsScalarTower R S.obj N] [Module.Finite S.obj N]
variable {q : PrimeSpectrum S.obj}
variable {hq : (IsLocalRing.closedPoint R).asIdeal =
  q.asIdeal.comap (algebraMap R S.obj)}

end Module.Devissage.CompleteAt

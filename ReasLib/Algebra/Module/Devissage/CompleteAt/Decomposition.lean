/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Devissage.Complete.Decomposition
public import ReasLib.Algebra.Module.Devissage.CompleteAt.Flat
public import ReasLib.RingTheory.Flat.Locus

/-!
# Decomposition from a complete module dévissage at a prime

This file records the decomposition obtained after a principal localization from a complete
module dévissage at a prime where the module is flat over the base.
-/

@[expose] public section

open AlgebraicGeometry CommRingCat
open scoped DirectSum

universe u

namespace Module.Devissage.CompleteAt

variable {R : Type u} [CommRing R]
variable {S : FGAlgCat.{u} R} [Algebra.FinitePresentation R S.obj]
variable {N : FGModuleCat.{u} S.obj} [Module R N] [IsScalarTower R S.obj N]
  [Module.FinitePresentation S.obj N]
variable {r : PrimeSpectrum R} {q : PrimeSpectrum S.obj}
variable {hq : r.asIdeal = q.asIdeal.comap (algebraMap R S.obj)}

end Module.Devissage.CompleteAt

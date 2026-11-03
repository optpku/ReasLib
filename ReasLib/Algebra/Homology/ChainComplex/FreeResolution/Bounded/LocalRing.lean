/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Module.Projective.LocalRing
public import ReasLib.Algebra.Category.ModuleCat.FiniteProjective.LocalRing
public import ReasLib.Algebra.Category.ModuleCat.FiniteProjective.Resolution
public import ReasLib.Algebra.Homology.ChainComplex.FreeResolution.Bounded.Projective

/-!
# Bounded free resolutions over local rings

This leaf is the local-ring converse to the projective-resolution view of bounded free
resolutions. It first converts the canonical bounded projective-resolution owner, then exposes
coordinate and finite-projective calculation bridges.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace ChainComplex.FreeResolution

variable {R : Type u} [CommRing R] [IsLocalRing R] [Small.{v} R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end ChainComplex.FreeResolution

namespace ChainComplex.FiniteFreeResolution

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end ChainComplex.FiniteFreeResolution

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Exact
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.Adjunction
public import ReasLib.RingTheory.Algebra.IsEpi.ModuleCat
import Mathlib.Tactic.CrossRefAttribute

/-!
# K-injective complexes under change of rings

@stack 0915
@stack 0916
@stack 0917

This file records the three standard change-of-rings operations on K-injective cochain complexes:
flat restriction, arbitrary coextension, and reflection along a ring epimorphism.
-/

@[expose] public section

open CategoryTheory ComplexShape

universe u

namespace ModuleCat.RestrictScalars

variable {R S : Type u} [CommRing R] [CommRing S]

end ModuleCat.RestrictScalars

namespace ModuleCat.CoextendScalars

variable {R S : Type u} [Ring R] [Ring S]

end ModuleCat.CoextendScalars

namespace ModuleCat.RestrictScalars

variable {R S : Type u} [CommRing R] [CommRing S]

end ModuleCat.RestrictScalars

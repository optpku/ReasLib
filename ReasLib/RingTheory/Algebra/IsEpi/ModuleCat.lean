/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.Ring.Epi
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Restrict
public import ReasLib.RingTheory.Algebra.IsEpi.TensorSquare
import Mathlib.Tactic.CrossRefAttribute

/-!
# Restriction of scalars along algebra epimorphisms

@stack 08YS

An algebra epimorphism is exactly a map for which restriction of scalars on module categories is
fully faithful.  The public criterion keeps `Nonempty FullyFaithful` as the source-facing
proposition, while the `Full` instance is exposed separately so ordinary typeclass-driven module
arguments do not need local instance reconstruction.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace Algebra.IsEpi

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

end Algebra.IsEpi

namespace RingHom

variable {R S : Type u} [CommRing R] [CommRing S]

end RingHom

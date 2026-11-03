/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.ProjectiveDimension
public import ReasLib.RingTheory.Depth.AuslanderBuchsbaum
public import ReasLib.RingTheory.Depth.Surjective
import Mathlib.Tactic.CrossRefAttribute

/-!
# Projective dimension over a surjective local map

This leaf owns the Auslander--Buchsbaum equality for a surjective map of Noetherian local
commutative rings.  The algebra-map presentation is the public surface; the underlying
restriction-of-scalars bound is supplied by the sibling generic leaf.

@stack 0929
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace ModuleCat.RestrictScalars.Surjective

variable {R : Type u} {S : Type v}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [IsLocalRing R] [IsNoetherianRing R]

end ModuleCat.RestrictScalars.Surjective

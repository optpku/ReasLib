/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Smooth.Locus
public import Mathlib.Tactic.TFAE
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.AlgHom.Lifting
public import ReasLib.RingTheory.RingHom.Fiber.ResidueField
public import ReasLib.RingTheory.RingHom.Local.AtPrime
public import ReasLib.RingTheory.RingHom.SmallExtension
public import ReasLib.RingTheory.RingHom.SquareZero.Local
public import ReasLib.RingTheory.Smooth.AtPrime

@[expose] public section

/-!
# Infinitesimal lifting at a prime

This leaf owns the reusable local lifting predicates behind Stacks Lemma
10.141.2.  The extension map is an explicit `R`-algebra homomorphism; its
underlying ring homomorphism supplies the square-zero or small-extension
owner and the canonical target closed point.  Thus the predicates do not
silently require the base ring to be local and do not choose an ambient
`Algebra B' B` instance.

The converse criteria test rings in `Type (max u v)`, which contains the
localizations and quotients of finite polynomial presentations used in the
source proof. Forward implications allow arbitrary test universes, with
the same test universes on both sides of each implication.

@stack 02HT
-/

universe u v w x

namespace Algebra.IsSmoothAt

section

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

namespace SmallExtensionLifts

end SmallExtensionLifts

end

end Algebra.IsSmoothAt

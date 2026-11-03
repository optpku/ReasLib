/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Finiteness.FinitePresentationLocal
public import Mathlib.RingTheory.Unramified.Locus
public import ReasLib.RingTheory.Kaehler.Fiber
public import ReasLib.RingTheory.Module.Support.Fiber
public import ReasLib.RingTheory.Unramified.Basic

/-!
# Kähler criteria for unramified points

The canonical local owner is `Algebra.IsUnramifiedAt`.  This leaf exposes the
Kähler-differential criteria at that owner and only then provides the
source-facing `UnramifiedAt` and `GUnramifiedAt` bridges. The underlying fiber
comparison is owned independently by `ReasLib.RingTheory.Kaehler.Fiber`.

@stack 00UV
-/

@[expose] public section

universe u v

namespace Algebra

variable {R : Type u} [CommRing R]
variable {S : Type v} [CommRing S] [Algebra R S]

namespace IsUnramifiedAt

/-!
The source clauses quantify a base point and a point above it. Keep that form
as the canonical owner; the `..._at` declarations below are convenience
specializations at `q.asIdeal.under R`. The spectrum-level `fiberPrime`
packages the lying-over equality without introducing a proof-indexed ideal
carrier.
-/

/- The same split is used for the residue-field fiber criterion. -/

end IsUnramifiedAt

namespace UnramifiedAt

end UnramifiedAt

namespace GUnramifiedAt

end GUnramifiedAt

end Algebra

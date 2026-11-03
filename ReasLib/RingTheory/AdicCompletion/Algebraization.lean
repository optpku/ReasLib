/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Algebraization of quotients of adic completions

@stack 0ALR

The algebraization criterion is owned here at the ring-map level.  The
`AlgHom` refinement below keeps the base-algebra structure needed by chapter
applications, while the ring-map theorem is reusable without an auxiliary
algebra structure on the target.
-/

universe u v w x

namespace AdicCompletion.Algebraization

variable {A : Type u} {B : Type v}
variable [CommRing A] [IsNoetherianRing A]
variable [CommRing B] [Algebra A B] [Algebra.FiniteType A B]

/- The ring-map form is the canonical owner: the target need not be presented
as an `A`-algebra, and the conormal module is taken over the completed source. -/

-- Proof strategy: apply the Noetherian adic algebraization theorem to the finite-type
-- presentation of `B`; the annihilator bound kills the kernel cotangent obstruction and
-- yields a finite-type model whose completion is ring-equivalent to `C`.

/- The algebra form is a separate companion rather than the root owner: it
retains scalar compatibility in the output and is the convenient chapter view. -/

-- Proof strategy: apply the ring-map algebraization theorem to `φ.toRingHom`, then use the
-- scalar compatibility of `φ` and the canonical completion algebra structures to upgrade the
-- resulting ring equivalence to an `A`-algebra equivalence.

end AdicCompletion.Algebraization

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.RingTheory.Bezout
public import ReasLib.RingTheory.Ideal.Principal
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Finite modules over Bezout domains

This leaf records the finite-free and torsion-splitting consequences of the
Bezout property.  The torsion submodule and its quotient remain the canonical
Mathlib objects; no auxiliary presentation or chosen basis is exposed.

@stack 0ASU
-/

open scoped DirectSum

universe u v

namespace Module.IsTorsionFree

-- Proof strategy: choose finitely many generators and induct on their number.
-- Project the last generator onto the principal ideal determined by its
-- coefficient ideal; over a Bezout domain that ideal is free of rank at most
-- one.  Split the projection, apply the induction hypothesis to its
-- torsion-free kernel, and combine the free summands.

end Module.IsTorsionFree

namespace Submodule

-- Proof strategy: a finite generating set of `N` uses only finitely many
-- coordinates of a basis of `F`, so move `N` into a finite free direct summand.
-- Induct on its rank: the image under the last coordinate is a principal ideal,
-- split that free rank-at-most-one image, and recurse on the kernel.

end Submodule

namespace Module.Finite

variable {R : Type u} [CommRing R] [hDomain : IsDomain R] [hBezout : IsBezout R]
variable {M : Type v} [AddCommGroup M] [Module R M]

-- Proof strategy: use the canonical finite quotient instance and the standard
-- torsion-free instance on `M ⧸ Submodule.torsion R M`, then apply
-- `Module.IsTorsionFree.freeOfFiniteOfIsBezout`.

-- Proof strategy: the preceding free quotient is projective, so split the
-- quotient map.  Combine a chosen section with the torsion inclusion, prove
-- that the resulting product map is bijective using the quotient kernel, and
-- turn it into a linear equivalence.

end Module.Finite

namespace Module.Finite

-- Proof strategy: obtain the torsion splitting from `Module.Finite.torsionSplit`.
-- Transport finite generation from `M` across the equivalence and then to the
-- second product factor.

end Module.Finite

namespace Module.FinitePresentation

variable {R : Type u} [CommRing R] [IsDomain R] [IsBezout R]
variable {M : Type v} [AddCommGroup M] [Module R M]

-- Proof strategy: obtain `Module.Finite R M` from finite presentation and apply
-- `Module.Finite.torsionQuotientFree`.

-- Proof strategy: obtain `Module.Finite R M` from finite presentation and apply
-- `Module.Finite.torsionSplit`.

-- Proof strategy: apply the local cyclic-retract theorem 0ASQ to the finite
-- torsion submodule, using that maximal localizations of a Bezout domain are
-- valuation rings.  Any summand indexed by `f j = 0` is torsion-free, so its
-- map into the torsion module vanishes; discard those coordinates and retain
-- only the nonzero principal quotients while transporting the retraction.

end Module.FinitePresentation

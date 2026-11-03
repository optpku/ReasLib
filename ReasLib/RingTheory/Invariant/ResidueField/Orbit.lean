/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Invariant.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import ReasLib.RingTheory.LocalRing.ResidueField.Map
public import ReasLib.RingTheory.LocalRing.ResidueField.LiesOver

@[expose] public section

/-!
# Residue-field transport along an invariant orbit

This leaf keeps Mathlib's canonical residue-field equivalence and packages
the orbit specialization used by invariant extensions.  The residue-field
algebra structures are pair-dependent, so they remain scoped in the result
instead of competing global instances.
@stack 09ED
-/

open scoped Pointwise

universe u v w

namespace Ideal.ResidueField.Invariant

variable {A : Type u} {B : Type v}
variable [CommRing A] [CommRing B] [Algebra A B]
variable {G : Type w} [Group G] [MulSemiringAction G B] [SMulCommClass G A B]

-- Proof strategy: rewrite pointwise ideal transport with
-- `Ideal.pointwise_smul_eq_comap` and use `h`; cancellation by the inverse algebra equivalence
-- converts the equality `g • q = q'` into the displayed comap equality.

-- Proof strategy: apply the map-comap correspondence for the surjective ring homomorphism
-- underlying `MulSemiringAction.toAlgEquiv A B g`, then discharge the comap side with
-- `comap_eq_of_smul_eq`.

-- Proof strategy: install the two lying-over residue-field algebra structures and apply
-- `AlgEquiv.Algebra.isSeparable_iff` to `algEquivOfSmulEq p q q' g h`.

end Ideal.ResidueField.Invariant

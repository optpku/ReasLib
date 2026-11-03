/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Invariant.Profinite
public import ReasLib.RingTheory.Invariant.ResidueField

@[expose] public section

/-!
# Residue fields of profinite invariant extensions

This file extends the finite invariant-extension API to continuous actions of
profinite groups on discrete rings.  The fraction-field layer mirrors the
corresponding Mathlib declarations, while the residue-field layer installs the
canonical structures attached to a lying-over pair.
@stack 0BRK
-/

universe u v w x y

namespace Ideal.IsFractionRing

variable {A : Type u} {B : Type v}
variable [CommRing A] [CommRing B] [Algebra A B]

-- Proof strategy: first obtain integrality of `B / A` from
-- `Algebra.IsInvariant.isIntegral_of_profinite`. In the proof of `normal_iff`, represent each
-- element of `L` by a quotient from `B ⧸ Q`, choose an open normal subgroup fixing the finitely
-- many coefficients involved, and apply the finite-quotient theorem
-- `Ideal.IsFractionRing.normal` to the corresponding fixed-point subalgebra.

end Ideal.IsFractionRing

namespace IsFractionRing

variable {A : Type u} {B : Type v}
variable [CommRing A] [CommRing B] [Algebra A B]

-- Proof strategy: adapt Mathlib's cofiltered lifting argument for
-- `Ideal.Quotient.stabilizerHom_surjective_of_profinite`: for every open normal subgroup use the
-- finite invariant theorem `IsFractionRing.stabilizerHom_surjective`, make the finite sets of
-- compatible lifts into a cofiltered system, and recover an element of `G` from a section of that
-- system. Equality of field automorphisms is checked on the fraction-ring generators.

end IsFractionRing

namespace Ideal.ResidueField.Invariant

variable {A : Type u} {B : Type v}
variable [CommRing A] [CommRing B] [Algebra A B]

-- Proof strategy: install `Ideal.ResidueField.LiesOver.quotientAlgebra` and the canonical scalar
-- towers from the lying-over pair, then specialize `Ideal.IsFractionRing.normal_of_profinite` to
-- the fraction fields `p.ResidueField` and `q.ResidueField`.

-- Proof strategy: unfold the residue-field `stabilizerHom`, install the same quotient algebra and
-- scalar towers as in `normal_of_profinite`, and apply
-- `IsFractionRing.stabilizerHom_surjective_of_profinite G p q` to the two residue fields.

end Ideal.ResidueField.Invariant

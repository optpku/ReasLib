/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Invariant.Galois
public import ReasLib.Algebra.Group.Action.Stabilizer
public import ReasLib.RingTheory.LocalRing.ResidueField.LiesOver

@[expose] public section

/-!
# Residue fields of invariant ring extensions

@stack 0BRJ

This leaf specializes Mathlib's fraction-ring invariant theory to residue
fields at a lying-over pair.  It hides the quotient-algebra scalar towers but
keeps the induced residue-field algebra scoped, since that structure depends
on the chosen pair of primes.
-/

open scoped Pointwise

universe u v

namespace Ideal.ResidueField.Invariant

variable {A : Type u} {B : Type v}
variable [CommRing A] [CommRing B] [Algebra A B]

-- Proof strategy: install the quotient algebra and the two scalar towers from
-- `Ideal.ResidueField.LiesOver`; then specialize `Ideal.IsFractionRing.normal G p q` to the
-- fraction fields `p.ResidueField` and `q.ResidueField`.

-- Proof strategy: unfold `stabilizerHom`, install the same quotient algebra and scalar towers, and
-- apply `IsFractionRing.stabilizerHom_apply_apply_mk`.

-- Proof strategy: unfold `stabilizerHom`, install the lying-over quotient algebra and scalar
-- towers, and apply `IsFractionRing.stabilizerHom_surjective G p q` to the two residue fields.

-- Proof strategy: `MulAction.stabilizerHomOfFixed q hfixed` is bijective because it is the
-- identity on ambient group elements.  Its composite with `stabilizerHom` is surjective by
-- `stabilizerHom_surjective`.  For injectivity, rewrite the kernel of the stabilizer action with
-- `IsFractionRing.ker_stabilizerHom`; under the globally-fixed identification this is
-- `q.inertia G`, and `hinertia = ⊥` makes the kernel trivial.

-- Proof strategy: unfold `stabilizerQuotientInertiaEquiv` and `stabilizerHom`, then apply
-- `IsFractionRing.stabilizerQuotientInertiaEquiv_mk`; both constructions use the same locally
-- pinned residue-field algebra and scalar towers.

end Ideal.ResidueField.Invariant

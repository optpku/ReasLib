/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Ideal.Inertia
public import ReasLib.RingTheory.Invariant.FixedPoints.QuotientGroup
public import ReasLib.RingTheory.Invariant.FixedPoints.ResidueField
public import ReasLib.RingTheory.Invariant.ResidueField

@[expose] public section

/-!
# Decomposition quotients and residue fields of fixed subalgebras

For a prime `m` in a finite invariant extension, the decomposition group modulo inertia acts on
the inertia-fixed subalgebra.  This leaf identifies that quotient with the Galois group of the
residue extension between the decomposition- and inertia-fixed subalgebras.
@stack 0BU6
-/

open scoped Pointwise

universe u v w

namespace Ideal.ResidueField.Invariant.Decomposition

variable {A : Type u} {B : Type v} {G : Type w}
variable [CommRing A] [CommRing B] [IsDomain B] [Algebra A B]
variable [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G A B]

-- Proof strategy: unfold `fixedAlgebra`, `action`, and `Ideal.decompositionQuotient`; this is
-- exactly `FixedPoints.quotientIsGaloisGroup (Ideal.inertia_le_stabilizer m)`, using normality of
-- inertia in the decomposition group.

-- Proof strategy: unfold `fixedAlgebra` and apply
-- `FixedPoints.under_liesOver_under_of_le (Ideal.inertia_le_stabilizer m) m`.

-- Proof strategy: unfold `action` and `Ideal.decompositionQuotient`, then specialize
-- `FixedPoints.quotientAction_smul_under_of_le_stabilizer` to the inertia/decomposition inclusion;
-- the decomposition group stabilizes `m` by definition.

-- Proof strategy: prove subgroup extensionality.  Lift a quotient element to the decomposition
-- group; membership in the displayed inertia says its action on the residue field is trivial.
-- Translate this with `Ideal.mem_inertia_iff` to membership of the representative in `m.inertia
-- G`, whose class in the decomposition quotient is one.  The reverse inclusion is immediate.

-- Proof strategy: unfold `residueHom` and apply
-- `Ideal.ResidueField.Invariant.homOfFixed_bijective`.  Supply `smul_inertiaUnder m` for global
-- stability and `inertia_eq_bot m` for the trivial-inertia hypothesis; `isGaloisGroup m` supplies
-- the invariant extension.

-- Proof strategy: install the named action, fixed-subalgebra Galois structure, lying-over pair,
-- and residue algebra.  Use the finite decomposition quotient together with
-- `residueHom_bijective` to obtain the canonical residue-field `IsGaloisGroup`, then apply
-- `IsGaloisGroup.isGalois`.

-- Proof strategy: apply `Nat.card_congr` to the equivalence obtained from
-- `Equiv.ofBijective (residueHom m) (residueHom_bijective m)` and reverse the resulting equality.

end Ideal.ResidueField.Invariant.Decomposition

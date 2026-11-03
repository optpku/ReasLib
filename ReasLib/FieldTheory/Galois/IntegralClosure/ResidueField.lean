/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.Galois.IntegralClosure
public import ReasLib.RingTheory.Invariant.ResidueField.Profinite
public import ReasLib.RingTheory.Invariant.ResidueField.Orbit
public import ReasLib.RingTheory.LocalRing.Integral

@[expose] public section

/-!
# Residue fields of Galois integral closures

This file specializes the profinite invariant residue-field API to the
integral closure of an integrally closed domain in a possibly infinite Galois
extension of its fraction field.

@stack 0BRK
@stack 09ED
-/

universe u v w

namespace integralClosure.ResidueField

variable {A : Type u} {L : Type w}
variable [CommRing A] [Field L] [Algebra A L]

section Base

variable [IsDomain A] [IsLocalRing A]

end Base

-- Proof strategy: use `integralClosure.isGaloisGroup` to obtain the canonical invariant Galois
-- action and `integralClosure.continuousSMul` for its discrete continuity, then specialize
-- `Ideal.ResidueField.Invariant.normal_of_profinite` to `Gal(L/K)` and the lying-over pair
-- `(p, q)`.

-- Proof strategy: install the same canonical Galois invariant action and continuous action as in
-- `normal`, then apply
-- `Ideal.ResidueField.Invariant.stabilizerHom_surjective_of_profinite` with `G := Gal(L/K)`.

-- Proof strategy: obtain `σ : Gal(L/K)` with `σ • q = q'` from
-- `integralClosure.exists_smul_eq_of_under_eq`, install the canonical lying-over instance for
-- `q'` over `q.under A`, and apply
-- `Ideal.ResidueField.Invariant.isSeparable_iff_of_smul_eq`.

-- Proof strategy: use `q.over_def p` and `q'.over_def p` to identify the two contractions, apply
-- `isSeparable_iff_of_under_eq`, and transport the locally installed residue-field algebra
-- structures along those contraction equalities.

-- Proof strategy: install `Ideal.ResidueField.algebraOfLiesOver p q`, take normality from
-- `normal (K := K) p q`, and combine its algebraicity/normality component with the explicit
-- separability hypothesis `hsep` to construct the canonical `IsGalois` instance.

end integralClosure.ResidueField

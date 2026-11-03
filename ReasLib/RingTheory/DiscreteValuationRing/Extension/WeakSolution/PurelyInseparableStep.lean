/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DiscreteValuationRing.Extension.WeakSolution
public import ReasLib.FieldTheory.PurelyInseparable.FiniteTower
public import ReasLib.RingTheory.Normal.Nagata
import ReasLib.RingTheory.Localization.Away.FiniteExtension.PrincipalQuotient
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Separable replacement of a prime purely inseparable solution step

This module owns the reusable existence contract behind Lemma 15.117.5.  The source theorem is
kept at the `IsSolutionFor` layer: the purely inseparable step, its prime finite dimension, the
Nagata hypothesis, and separability of the original fraction-field extension remain explicit in
the declaration, while the chapter file only provides a traceable recall.

@stack 0GLV
@stack 0BRN
-/

universe u v w x y z

namespace IsSolutionFor

section

variable {A : Type u} {B : Type v} {K : Type w} {L : Type x} {K1 : Type y} {K2 : Type z}
variable [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
variable [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
variable [Algebra A B] [IsExtensionOfDiscreteValuationRings A B]
variable [Field K] [Algebra A K] [IsFractionRing A K]
variable [Field L] [Algebra A L] [Algebra B L] [Algebra K L] [IsFractionRing B L]
variable [IsScalarTower A B L] [IsScalarTower A K L]
variable [Field K1] [Algebra K K1] [Algebra A K1] [IsScalarTower A K K1]
variable [FiniteDimensional K K1]
variable [Field K2] [Algebra K1 K2] [Algebra K K2] [Algebra A K2]
variable [IsScalarTower K K1 K2] [IsScalarTower A K K2] [IsScalarTower A K1 K2]
variable [FiniteDimensional K1 K2] [FiniteDimensional K K2]
variable {p : ℕ} [Fact p.Prime] [CharP K p]
variable [Algebra.IsSeparable K L] [NagataRing B] [IsPurelyInseparable K1 K2]

-- Proof strategy: choose a generator `beta` of the prime-degree purely inseparable extension with
-- `beta ^ p` in `integralClosure A K1`, after rescaling by a source denominator.  Present the
-- source and target normalizations by the corresponding monogenic `X ^ p - a` algebras.  Nagata
-- descent makes the source normalization finite, while separability of `L / K` controls the target
-- reduced tensor branch.  Apply the functorial principal-power quotient lifting theorem 0GLU to
-- the two away-isomorphisms, then deform the inseparable polynomial by the chosen uniformizer to a
-- separable polynomial.  Its finite field factor defines `K3`; the quotient squares identify the
-- localized branches deeply enough for the adic formal-smoothness criterion to transport `hK2`
-- to `K3`.  Finally assemble the algebra towers and finite-dimensional witnesses.

-- Proof strategy: unpack `hsol` and induct on `Field.insepDegree K K1`.  If the inseparable degree
-- is one, the chosen solution is already separable.  Otherwise use the finite purely inseparable
-- tower API to factor through an intermediate field whose last step has prime purely inseparable
-- degree.  Apply `exists_separable_of_purelyInseparable_prime` to replace that last step by a
-- separable solution, use finite-extension stability to align the resulting towers, and invoke
-- multiplicativity of inseparable degree to obtain a strictly smaller induction parameter.

end

end IsSolutionFor

end

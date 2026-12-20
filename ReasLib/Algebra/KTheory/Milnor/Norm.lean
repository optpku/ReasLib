/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.KTheory.Milnor.Residue
public import ReasLib.RingTheory.Localization.AtPrime.FractionRing
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.DedekindDomain.Dvr

/-!
# Localizations and intermediate fields for Milnor K-theory norms

For a field `k`, each monic irreducible polynomial `p` determines a discrete valuation ring
by localizing `k[X]` at `(p)`. This module identifies its fraction field with the rational
function field `k(X)` and singles out the prime `(X)` at the origin.
For a finite field extension `L/k`, it also defines the intermediate fields generated
over `k` by successive initial segments of a chosen basis of `L`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

universe u v w

set_option backward.privateInPublic true

namespace MilnorK

private abbrev NormPrime (k : Type u) [Field k] :=
  {p : Polynomial k // p.Monic ∧ Irreducible p}

private instance primeFact (k : Type u) [Field k] (p : NormPrime k) : Fact (Irreducible p.1) :=
  ⟨p.2.2⟩

private noncomputable abbrev primeIdeal (k : Type u) [Field k] (p : NormPrime k) : Ideal (Polynomial k) :=
  Ideal.span {p.1}

private instance primeIdealPrime (k : Type u) [Field k] (p : NormPrime k) :
    (primeIdeal k p).IsPrime :=
  inferInstanceAs (Ideal.span {p.1}).IsPrime

private instance primeDVR (k : Type u) [Field k] (p : NormPrime k) :
    IsDiscreteValuationRing (Localization.AtPrime (primeIdeal k p)) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
    (Polynomial k)
    (fun (h : primeIdeal k p = ⊥) ↦ p.2.2.ne_zero (Ideal.span_singleton_eq_bot.mp h))
    (Localization.AtPrime (primeIdeal k p))

private noncomputable def primeFractionMap (k : Type u) [Field k] (p : NormPrime k) :
    RatFunc k →+* FractionRing (Localization.AtPrime (primeIdeal k p)) :=
  -- Local instance justification (defeq pin): the fraction-ring comparison fixes this localization algebra in its result type.
  letI : Algebra (Localization.AtPrime (primeIdeal k p)) (RatFunc k) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe
      (Localization.AtPrime (primeIdeal k p)) (RatFunc k)
      (primeIdeal k p).primeCompl (nonZeroDivisors (Polynomial k))
      (primeIdeal k p).primeCompl_le_nonZeroDivisors
  (Localization.AtPrime.fractionRingAlgEquiv (primeIdeal k p) :
    FractionRing (Localization.AtPrime (primeIdeal k p)) ≃ₐ[
      Localization.AtPrime (primeIdeal k p)] RatFunc k).symm.toRingHom

private noncomputable def zeroPrime (k : Type u) [Field k] : NormPrime k :=
  ⟨Polynomial.X, Polynomial.monic_X, Polynomial.irreducible_X⟩

private noncomputable def normStage (k L : Type u) [Field k] [Field L] [Algebra k L]
    [Module.Finite k L] (m : ℕ) : IntermediateField k L :=
  IntermediateField.adjoin k
    {a | ∃ r : Fin (Module.finrank k L), r.1 < m ∧ a = Module.finBasis k L r}

end MilnorK

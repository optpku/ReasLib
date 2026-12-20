/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.MvPolynomial.Localization
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Fraction rings under multivariate coefficient base change

This leaf owns the canonical comparison between the fraction ring of a
multivariate polynomial ring and the fraction ring after extending
coefficients to a chosen fraction-field model.  It is indexed by an arbitrary
variable type, rather than by a presentation-specific finite index.
-/

@[expose] public section

universe u v w

namespace MvPolynomial.FractionRing

variable {σ : Type u} {R : Type v} {K : Type w}
variable [CommRing R] [IsDomain R]
variable [Field K] [Algebra R K] [IsFractionRing R K]

-- Mathlib deliberately keeps this lift out of global typeclass search to avoid algebra diamonds.
attribute [local instance] _root_.FractionRing.liftAlgebra _root_.FractionRing.isScalarTower_liftAlgebra

/-- The chosen fraction-field model maps into the fraction ring of a
multivariate polynomial ring through coefficient constants. -/
noncomputable def coefficientLift :
    K →+* _root_.FractionRing (MvPolynomial σ R) :=
  IsFractionRing.lift
    (K := K) (L := _root_.FractionRing (MvPolynomial σ R))
    (g := algebraMap R (_root_.FractionRing (MvPolynomial σ R)))
    (FaithfulSMul.algebraMap_injective R (_root_.FractionRing (MvPolynomial σ R)))

/-- The coefficient-extension polynomial map into the original rational
function field.  It sends variables to their canonical rational functions. -/
noncomputable def baseChangeBackward :
    MvPolynomial σ K →+* _root_.FractionRing (MvPolynomial σ R) :=
  MvPolynomial.eval₂Hom coefficientLift
    (fun i ↦
      algebraMap (MvPolynomial σ R) (_root_.FractionRing (MvPolynomial σ R))
        (MvPolynomial.X i))

/-- The fraction-field map induced by extending polynomial coefficients from
`R` to its chosen fraction-field model `K`. -/
noncomputable def baseChangeForward :
    _root_.FractionRing (MvPolynomial σ R) →+*
      _root_.FractionRing (MvPolynomial σ K) :=
  IsFractionRing.map
    (K := _root_.FractionRing (MvPolynomial σ R))
    (L := _root_.FractionRing (MvPolynomial σ K))
    (j := MvPolynomial.map (algebraMap R K))
    (MvPolynomial.map_injective (σ := σ) (f := algebraMap R K)
      (IsFractionRing.injective R K))

end MvPolynomial.FractionRing

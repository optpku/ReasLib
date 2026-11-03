/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.QuasiFinite.LocalizationOfQuasiFinite
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic

@[expose] public section

universe u

noncomputable section

open PowerSeries

namespace PowerSeries.LaurentConstant

/-- The subring `A` of `PowerSeries (LaurentSeries k)` consisting of series whose constant
term lies in the image of `k →+* LaurentSeries k`. -/
def baseSubring (k : Type u) [Field k] : Subring (PowerSeries (LaurentSeries k)) :=
  (algebraMap k (LaurentSeries k)).range.comap constantCoeff

/-- The subring `C` of `PowerSeries (LaurentSeries k)` consisting of series whose constant
term lies in the image of `Polynomial k →+* LaurentSeries k`. -/
def polynomialSubring (k : Type u) [Field k] : Subring (PowerSeries (LaurentSeries k)) :=
  (algebraMap (Polynomial k) (LaurentSeries k)).range.comap constantCoeff

/-- The constant series whose constant term is the image of `Polynomial.X`, as an element
of `polynomialSubring k`. -/
def generator (k : Type u) [Field k] : polynomialSubring k :=
  ⟨C (algebraMap (Polynomial k) (LaurentSeries k) Polynomial.X),
    Subring.mem_comap.mpr
      ((constantCoeff_C (algebraMap (Polynomial k) (LaurentSeries k) Polynomial.X)).symm ▸
        RingHom.mem_range_self _ Polynomial.X)⟩

/-- The inclusion `A →+* C` of constant-term subrings. -/
def toIntermediate (k : Type u) [Field k] : baseSubring k →+* polynomialSubring k :=
  Subring.inclusion (by
    intro f hf
    change constantCoeff f ∈ (algebraMap k (LaurentSeries k)).range at hf
    change constantCoeff f ∈ (algebraMap (Polynomial k) (LaurentSeries k)).range
    rcases hf with ⟨x, hx⟩
    refine ⟨Polynomial.C x, ?_⟩
    rw [Polynomial.C_eq_algebraMap]
    simpa [LaurentSeries.algebraMap_apply] using hx)

/-- The prime `p ⊂ C` of series with vanishing constant term. -/
def positiveDegreeIdeal (k : Type u) [Field k] : Ideal (polynomialSubring k) :=
  RingHom.ker (constantCoeff.comp (polynomialSubring k).subtype)

/-- The ideal `m_C = yC + p` at which `C` is localized. -/
def localizationIdeal (k : Type u) [Field k] : Ideal (polynomialSubring k) :=
  Ideal.span {generator k} ⊔ positiveDegreeIdeal k

end PowerSeries.LaurentConstant

namespace RingHom

end RingHom

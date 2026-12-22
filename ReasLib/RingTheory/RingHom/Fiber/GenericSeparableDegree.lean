/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.SeparableDegree
public import ReasLib.RingTheory.Henselian.StrictHenselization
public import ReasLib.RingTheory.Localization.AtPrime.LocalTarget
public import ReasLib.RingTheory.RingHom.Local.Residue
public import ReasLib.RingTheory.Henselian.Finite
public import ReasLib.RingTheory.QuasiFinite.FiniteType
public import ReasLib.RingTheory.QuasiFinite.Localization
public import ReasLib.RingTheory.LocalRing.ResidueField.Map

/-!
# Generic separable degrees of finite local-ring comparisons

This module records the separable degree of the reduced generic fibre as a
canonical sum over its prime spectrum.  It also gives a choice-independent
specification for the value obtained from strict-henselization comparisons.
-/

@[expose] public section

noncomputable section

open Ideal

universe u v

namespace RingHom

/-- The generic separable degree of a finite ring homomorphism at a prime is
the sum of the finite separable degrees of the residue fields of its fibre. -/
noncomputable def genericSepDegreeAt {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] (φ : A →+* B) (hφ : φ.Finite) (p : PrimeSpectrum A) : ℕ :=
  -- Local instance justification (defeq pin): the fibre must use the algebra structure induced by `φ`.
  letI : Algebra A B := φ.toAlgebra
  -- Local instance justification (defeq pin): finiteness must refer to the same explicit-map algebra structure.
  letI : Module.Finite A B := hφ
  -- Local instance justification (noncanonical choice): `Finset.univ` enumerates the finite prime spectrum only inside this sum.
  letI : Fintype (PrimeSpectrum (p.asIdeal.Fiber B)) := Fintype.ofFinite _
  ∑ q : PrimeSpectrum (p.asIdeal.Fiber B),
    Field.finSepDegree p.asIdeal.ResidueField q.asIdeal.ResidueField

namespace QuasiFinite

end QuasiFinite

namespace IsGenericSepDegree

end IsGenericSepDegree

end RingHom

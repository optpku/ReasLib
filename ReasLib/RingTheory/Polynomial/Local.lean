/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.LocalRing.ResidueField.Polynomial
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.LocalRing.ResidueField.MaximalIdeal
public import ReasLib.RingTheory.Polynomial.Lifting
public import ReasLib.RingTheory.RingHom.Local.MaximalIdeal

@[expose] public section

/-!
# Polynomial local extensions

This leaf names the prime obtained by extending the maximal ideal of a local
ring to a one-variable polynomial ring.  It is the canonical owner for the
localization used to realize a transcendental residue-field extension.
-/

universe u v

namespace Polynomial.Local

/-- A monic polynomial over the residue field of a local ring lifts to a
monic polynomial over the local ring. -/
theorem exists_monic_lift_of_residueField
    (A : Type u) [CommRing A] [IsLocalRing A]
    (g : Polynomial (IsLocalRing.ResidueField A)) (hg : g.Monic) :
    ∃ f : Polynomial A, f.Monic ∧
      f.map (algebraMap A (IsLocalRing.ResidueField A)) = g :=
  Polynomial.exists_monic_lift_of_surjective
    (algebraMap A (IsLocalRing.ResidueField A)) IsLocalRing.residue_surjective g hg

/-- The extension of the maximal ideal of a local ring to its polynomial
ring. -/
noncomputable abbrev maximalIdealExtension (A : Type u) [CommRing A] [IsLocalRing A] :
    Ideal (Polynomial A) :=
  Ideal.map Polynomial.C (IsLocalRing.maximalIdeal A)

/-- The localization of `A[X]` at the extension of the maximal ideal of the
local ring `A`. -/
abbrev atMaximal (A : Type u) [CommRing A] [IsLocalRing A] : Type u :=
  Localization.AtPrime (maximalIdealExtension A)

/-- Reduction of a polynomial over a local ring to its residue field. -/
noncomputable abbrev reduction {A : Type u} [CommRing A] [IsLocalRing A]
    (f : Polynomial A) : Polynomial (IsLocalRing.ResidueField A) :=
  f.map (algebraMap A (IsLocalRing.ResidueField A))

end Polynomial.Local

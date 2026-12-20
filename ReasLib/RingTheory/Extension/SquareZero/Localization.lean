/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Smooth.Locus
public import ReasLib.RingTheory.Extension.SquareZero

/-!
# Localization of square-zero algebra extensions

Localization along the inverse image of a multiplicative subset induces a map
on square-zero extensions with specified coefficients and on their classes.
-/

@[expose] public section
noncomputable section
universe u

open Algebra

namespace Algebra.SquareZeroAlgExtension

variable {A B N : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable [AddCommGroup N] [Module B N]

/-- The inverse image of a multiplicative subset under an extension projection. -/
abbrev localizationSubmonoid (e : SquareZeroAlgExtension A B N) (S : Submonoid B) :
    @Submonoid e.carrier e.commRing.toMonoid.toMulOneClass :=
  -- Local instance justification (proof-local temporary data): unpack the stored middle ring.
  letI := e.commRing
  -- Local instance justification (proof-local temporary data): unpack its stored base algebra.
  letI := e.algebra
  S.comap e.toB.toRingHom

/-- The inverse-image submonoid has the expected underlying set. -/
theorem localizationSubmonoid_eq_comap (e : SquareZeroAlgExtension A B N)
    (S : Submonoid B) :
    (localizationSubmonoid e S : Set e.carrier) = e.toB ⁻¹' (S : Set B) := rfl

/-- Membership in the inverse-image submonoid is membership of the projection. -/
theorem mem_localizationSubmonoid (e : SquareZeroAlgExtension A B N) (S : Submonoid B)
    {x : e.carrier} :
    x ∈ localizationSubmonoid e S ↔ e.toB x ∈ S := Iff.rfl

private def localize_projectionRing (e : SquareZeroAlgExtension A B N) (S : Submonoid B) :
  -- Local instance justification (proof-local temporary data): unpack the stored middle ring.
  letI := e.commRing
  -- Local instance justification (proof-local temporary data): unpack its stored base algebra.
  letI := e.algebra
  Localization (localizationSubmonoid e S) →+* Localization S :=
  -- Local instance justification (proof-local temporary data): unpack the stored middle ring.
  letI := e.commRing
  -- Local instance justification (proof-local temporary data): unpack its stored base algebra.
  letI := e.algebra
  IsLocalization.map (Localization S) e.toB.toRingHom
    (le_rfl : localizationSubmonoid e S ≤ S.comap e.toB.toRingHom)

end Algebra.SquareZeroAlgExtension

namespace Algebra.Exal

variable (A B N : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable [AddCommGroup N] [Module B N]

end Algebra.Exal

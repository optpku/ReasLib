/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedSpectrum
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Spec.IdealSubobject
public import ReasLib.RingTheory.Ideal.Principal
public import ReasLib.RingTheory.LocalRing.Quotient
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Principal quotients and punctured spectra

This module re-exports punctured spectra, finite étale restriction, and the closed immersion
of affine spectra induced by a quotient. The algebraic imports provide principal ideals and
the local ring structure on a quotient by an element of the maximal ideal.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry IsLocalRing

noncomputable section

universe u

namespace AlgebraicGeometry.PuncturedSpectrum

variable {A : Type u} [CommRing A] [IsLocalRing A]

end AlgebraicGeometry.PuncturedSpectrum

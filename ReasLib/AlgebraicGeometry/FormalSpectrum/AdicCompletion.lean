/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AffineScheme.FinitePresentation
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.WeaklyAdic
public import ReasLib.AlgebraicGeometry.FormalSpectrum.AffineCompletion
public import ReasLib.AlgebraicGeometry.FormalSpectrum.PresheafColimit
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Formal spectra of adic completions

Canonical evaluation maps compare the quotient-power completion with the formal
spectrum of the inverse-limit completion ring.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.FormalAlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AffineFormalAlgebraicSpace

variable {A : Type u} [CommRing A]

end AlgebraicGeometry.AffineFormalAlgebraicSpace

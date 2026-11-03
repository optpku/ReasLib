/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.ChainComplex.FreeResolution
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Augmentation.NatRestriction
public import ReasLib.RingTheory.DividedPowers.Tate

/-!
# Tate resolutions as projective resolutions

This file forgets the multiplicative structure of a Tate resolution and restricts its
nonnegative integer-indexed chain complex to natural degrees.  The resulting explicit
projective resolution is the input required by Mathlib's left-derived-functor API.
-/

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex

universe u v w

namespace TateResolution

variable {R : Type u} {T : Type w} [CommRing R] [CommRing T] [Algebra R T]
variable {J : Type v} {pi0 : MvPolynomial J R →ₐ[R] T}

end TateResolution

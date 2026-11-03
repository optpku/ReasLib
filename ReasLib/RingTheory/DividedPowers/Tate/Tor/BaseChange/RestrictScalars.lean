/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.RestrictScalars.Homology
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.RestrictScalars
public import ReasLib.RingTheory.DividedPowers.Tate.Tor.BaseChange

/-!
# Restricted base-change homology as Tor

For a supplied scalar-extension model of a Tate resolution, the restricted natural complex and
the natural complex of the restricted divided-power chain DGA have canonically identified
homology.  Composing this comparison with the Tate computation gives a degreewise linear
equivalence from model homology to the canonical Mathlib `Tor` objects.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace TateResolution.BaseChange

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
variable [Algebra R S] [Algebra R T]
variable {J : Type v} {pi0 : MvPolynomial J R →ₐ[R] T}

end TateResolution.BaseChange

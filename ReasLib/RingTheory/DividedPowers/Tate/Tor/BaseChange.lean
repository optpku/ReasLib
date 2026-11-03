/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Tensor.HomologicalComplex
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.BaseChange.NatRestriction
public import ReasLib.RingTheory.DividedPowers.Tate.Tor

/-!
# Tor computed after explicit base change of a Tate resolution

A Tate resolution computes `Tor` in Mathlib's derived second variable.  Given an explicit
base-change model of its divided-power chain DGA, restriction of scalars identifies that Tor
complex with the restricted natural complex of the model.  No resolution or base-change model
is chosen in this file.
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

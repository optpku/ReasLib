/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor.ChangeOfRings
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor.SpectralSequence.Tor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Change-of-rings Tor spectral sequence

For a ring map `R ⟶ S`, an `R`-module `M`, and an `S`-module `N`, this leaf records the
spectral sequence
`Tor_n^S(Tor_m^R(M,S),N) ⟹ Tor_(m+n)^R(M,N)` in `ModuleCat S`.

@stack 068F
-/

@[expose] public section

open CategoryTheory
open scoped DerivedTensorChangeOfRings DerivedTensorWithAlgebra

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.TorSpectralSequence.ChangeOfRings

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

local notation "ModR" => ModuleCat R
local notation "ModS" => ModuleCat S
local notation "HS" => DerivedCategory.homologyFunctor ModS
local notation "singleR" => DerivedCategory.singleFunctor ModR (0 : ℤ)
local notation "singleS" => DerivedCategory.singleFunctor ModS (0 : ℤ)

namespace ConvergesTo

end ConvergesTo

namespace IsChangeOfRings

end IsChangeOfRings

end CategoryTheory.DerivedCategory.TorSpectralSequence.ChangeOfRings

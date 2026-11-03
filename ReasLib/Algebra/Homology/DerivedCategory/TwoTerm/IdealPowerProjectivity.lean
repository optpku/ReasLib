/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.Data.List.TFAE
public import ReasLib.Algebra.Homology.DerivedCategory.TwoTerm.ExtAnnihilation
public import ReasLib.AlgebraicGeometry.PrimeSpectrum.Notation
public import ReasLib.Algebra.Module.IdealProjective.Ext
public import ReasLib.Algebra.Module.IdealPower.Predicate
import Mathlib.Tactic.CrossRefAttribute

/-!
# Ideal-power projectivity for two-term derived modules

This file owns the source-facing equivalences between Ext-annihilation, cohomological
annihilation/projectivity, and finite basic-open localization criteria.

@stack 0G9K
-/

@[expose] public section

open CategoryTheory
open PrimeSpectrum
open scoped PrimeSpectrum

noncomputable section

universe u

namespace CategoryTheory

section

variable {R : Type u} [CommRing R]

local notation "DMod" => DerivedCategory (ModuleCat R)
local notation:max "H^" i:max => DerivedCategory.homologyFunctor (ModuleCat R) i

/- Proof strategy: use the two-term truncation triangle to identify annihilation of
`Ext¹_R(K, -)` by `I^c` with annihilation of `H⁻¹(K)` plus the Ext-one criterion for
`I^c`-projectivity of `H⁰(K)`.  Apply the canonical `Module.IsIdealProjective` Ext criterion in
both directions and finish the two-condition TFAE. -/

/- Proof strategy: combine `two_term_ideal_power_projectivity_tfae` with the Noetherian
finite-module form of two-term Ext annihilation.  Rewrite bounded ideal-power annihilation as
`Module.IsIdealPowerTorsion`, then apply the finite basic-open characterizations of
`Module.IsIdealProjective` and their finite-cover refinements to obtain conditions (4)-(6);
assemble the six implications with `List.tfae_finish`. -/

end

end CategoryTheory

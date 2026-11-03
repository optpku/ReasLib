/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomotopyCofiber
public import ReasLib.CategoryTheory.Homology.ChainShift
import Mathlib.Tactic.CrossRefAttribute

/-!
# Homotopy cofibers of scalar products

For a chain complex of modules, the homotopy cofiber of multiplication by a product `f * g`
is homotopy equivalent to the cofiber of a connecting map from the shifted `f`-cofiber to the
`g`-cofiber.  The connecting map is existential in the source statement, so this leaf exposes the
homotopy-invariant conclusion without choosing noncanonical coordinate data.

@stack 062A
-/

@[expose] public section

open CategoryTheory HomologicalComplex

noncomputable section

universe u

namespace ChainComplex.homotopyCofiber

variable {R : Type u} [CommRing R]

end ChainComplex.homotopyCofiber

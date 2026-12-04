/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Theory
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Exact sequence imports for Chern classes

This module brings together the Chern class setting and the short exact complex
interface for sheaves of modules. The sequence considered here has the
structure sheaf as its submodule, a finite locally free middle term of rank
`r`, and a finite locally free quotient of rank `r - 1`.
-/

@[expose] public section

open CategoryTheory
open scoped BigOperators

universe u

namespace AlgebraicGeometry.ChernClass.Theory

section Unit

variable {S X : Scheme.{u}} (δ : S → ℤ) (p : X ⟶ S)
variable [UniversallyCatenary S] [IsDimensionFunction δ] [LocallyOfFiniteType p]
variable  (E F : X.Modules) (r : ℕ)
variable [hE : Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
variable [hF : Scheme.Modules.IsFiniteLocallyFreeOfRank (r - 1) F]
variable (ι : Scheme.Modules.Hom (X := X) (SheafOfModules.unit X.ringCatSheaf) E)
  (q : E ⟶ F)
variable (hzero : CategoryStruct.comp (obj := X.Modules) ι q =
  (Limits.HasZeroMorphisms.zero (C := X.Modules) (SheafOfModules.unit X.ringCatSheaf) F).zero)
variable (hshort : (ShortComplex.mk (C := X.Modules) ι q hzero).ShortExact)

include hE hF hshort

end Unit

end AlgebraicGeometry.ChernClass.Theory

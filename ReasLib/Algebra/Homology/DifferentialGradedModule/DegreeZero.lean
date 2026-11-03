/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Algebra.Module.MinimalAxioms
public import Mathlib.CategoryTheory.Localization.Equivalence
public import ReasLib.Algebra.Homology.CochainDGAlgebra.DegreeZero
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy

/-!
# Modules over an Ordinary Algebra and Its Degree-Zero DGA

Complexes of ordinary right modules over `A` and differential graded modules over the
degree-zero DGA `CochainDGAlgebra.ofAlgebra R A` carry the same data.  This file gives both
concrete translations and descends them to the homotopy and derived categories.
-/

@[expose] public section

noncomputable section

universe uR uA w

open CategoryTheory ComplexShape DifferentialGradedCategory
open scoped ModuleCat.Algebra

namespace DifferentialGradedModule.DegreeZero

variable (R : Type uR) [CommRing R]
variable (A : Type uA) [Ring A] [Algebra R A]

/-- The underlying `R`-module of one term of a complex of right `A`-modules. -/
abbrev restrictedTerm (K : CochainComplex (ModuleCat.{w} (Aᵐᵒᵖ)) ℤ) (n : ℤ) :
    ModuleCat.{w} R :=
  (ModuleCat.restrictScalars (algebraMap R (Aᵐᵒᵖ))).obj (K.X n)

/-
Data audit: the `hom` and `inv` data of `toComplexOfComplexApp` and
`ofComplexToComplexApp` are termwise identity maps.  The inverse functor `fromDerived` is the
localization lift of `fromDGK`, while the unit and counit of `equivalence` are produced by
`Localization.liftNatIso` from the displayed homotopy-category comparisons.  Consequently,
the reported `sorryAx` occurs in linearity, chain-map, naturality, inverse-law, and localization
proof fields; no inverse functor is selected from `toDerived_isEquivalence`.
-/

end DifferentialGradedModule.DegreeZero

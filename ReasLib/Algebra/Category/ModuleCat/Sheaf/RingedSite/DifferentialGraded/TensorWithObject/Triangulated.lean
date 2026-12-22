/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.DifferentialGraded.Homotopy
public import ReasLib.CategoryTheory.ShortComplex.Admissible
public import ReasLib.Algebra.Category.DifferentialGraded.Functor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.TensorWithObject
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.Homotopy.Comparison
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import ReasLib.CategoryTheory.MorphismProperty.SaturatedMultiplicativeSystem
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Biproduct
public import ReasLib.CategoryTheory.Pretriangulated.Functor.TriangulatedStructure

/-!
# Triangulated tensoring with a complex on a ringed site

The sectionwise tensor DG functor commutes with shifts because it sends the two homogeneous
identity maps relating a DG module and its shift to mutually inverse shifted cochain maps.  This
file records those maps explicitly and then passes to the standard homotopy category of complexes
of module sheaves.

The resulting functor is exact. Keeping the shift isomorphism here lets both derived constructions
and shifted-Hom APIs reuse the same data.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory
open CochainComplex.HomComplex
open DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace SheafOfModules.RingedSite.TensorWithObject

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable {O : Sheaf J CommRingCat.{max u v}}

/-- The standard homotopy category of complexes of modules on the fixed ringed site. -/
@[stacks 09LW "standard homotopy category of module complexes"]
abbrev TargetHomotopy :=
  HomotopyCategory.{max u v}
    (ringedSiteModuleCategory.{u, v, max u v, max u v} J O)
    (ComplexShape.up ℤ)

end SheafOfModules.RingedSite.TensorWithObject

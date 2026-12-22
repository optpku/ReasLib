/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Algebra
public import ReasLib.Algebra.Homology.HomologicalComplex.Monoidal.Component
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.IntMonoidal
public import ReasLib.Algebra.Homology.HomologicalComplex.Monoidal.Symmetric
public import ReasLib.CategoryTheory.GradedObject.Monoid
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import ReasLib.CategoryTheory.Monoidal.Bimod.Module
import Mathlib.Tactic.CrossRefAttribute

/-!
# Differential graded modules as bimodule objects

Right differential graded modules over a differential graded algebra are canonically bimodule
objects between the tensor-unit monoid and the algebra.  Left modules use the opposite orientation.
This realizes relative tensor products as Mathlib's coequalizer-based balanced tensor product.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory ComplexShape
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [UnivLE.{max u v, w}]
variable {𝒪 : Sheaf J CommRingCat.{w}}

namespace DifferentialGradedModule

end DifferentialGradedModule

namespace DifferentialGradedAlgebra

/-- Scoped notation for left differential graded modules. -/
scoped[SheafOfModules.RingedSite.LeftDifferentialGradedModule] notation:max
    "LMod(" 𝒢:arg ", " "d" ")" =>
  _root_.SheafOfModules.RingedSite.DifferentialGradedAlgebra.LeftModule 𝒢

end DifferentialGradedAlgebra

open scoped SheafOfModules.RingedSite.LeftDifferentialGradedModule

namespace DifferentialGradedModule

end DifferentialGradedModule

end

end SheafOfModules.RingedSite

end

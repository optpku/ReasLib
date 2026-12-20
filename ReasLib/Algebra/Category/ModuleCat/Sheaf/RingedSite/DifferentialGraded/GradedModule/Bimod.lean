/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Algebra
public import ReasLib.Algebra.Homology.HomologicalComplex.Monoidal.Component
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.IntMonoidal
public import ReasLib.Algebra.Homology.HomologicalComplex.Monoidal.Symmetric
public import ReasLib.CategoryTheory.GradedObject.Monoid
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.CategoryTheory.GradedObject.Instances
public import ReasLib.CategoryTheory.Monoidal.Bimod.Module
import Mathlib.Tactic.CrossRefAttribute

/-!
# Graded modules as bimodule objects

The tensor-morphism presentation of a graded right module is canonically a bimodule from the
tensor-unit monoid to the underlying graded monoid of its algebra.  This bridge supplies the real
balanced tensor functor used to define relative graded flatness.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra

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

-- Local declaration justification (parser conflict): these lexical aliases keep bimodule formulas
-- readable without adding public notation beside the established graded-module `Mod(...)` scope.
local notation "ModO" => DifferentialGradedAlgebra.moduleCategory (J := J) (𝒪 := 𝒪)
local notation "GrdO" => GradedObject ℤ ModO

namespace DifferentialGradedAlgebra.GradedModule

end DifferentialGradedAlgebra.GradedModule

namespace DifferentialGradedAlgebra

/-- Scoped notation for left modules over an underlying graded algebra. -/
scoped[SheafOfModules.RingedSite.LeftGradedModule] notation:max
    "LGrMod(" A:arg ")" =>
  _root_.SheafOfModules.RingedSite.DifferentialGradedAlgebra.LeftGradedModule A

end DifferentialGradedAlgebra

open scoped SheafOfModules.RingedSite.LeftGradedModule

namespace DifferentialGradedAlgebra.GradedModule

end DifferentialGradedAlgebra.GradedModule

end

end SheafOfModules.RingedSite

end

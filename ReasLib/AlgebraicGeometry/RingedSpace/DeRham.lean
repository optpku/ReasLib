/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.PullbackCoefficients
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DeRham
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative de Rham complexes on ringed spaces

The construction is owned on arbitrary ringed sites.  This file supplies the concise ringed-space
specialization and notation whose owner does not depend on a textbook chapter.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.DeRham

variable {X S : RingedSpace.{u}}
variable [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat]
variable [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat]

/-- Modules over the inverse-image coefficient sheaf `f⁻¹𝒪_S`. -/
abbrev Modules (f : X ⟶ S) := SheafOfModules (TopCat.Sheaf.ringSheafOfComm (RingedSpace.pullbackCoefficients f))

end AlgebraicGeometry.RingedSpace.DeRham

namespace AlgebraicGeometry

/-- The relative de Rham complex of a morphism of ringed spaces. -/
scoped[AlgebraicGeometry] notation:max "Ωᵈᴿ[" f "]" => RingedSpace.DeRham.complex f

/-- Relative differential `p`-forms of a morphism of ringed spaces. -/
scoped[AlgebraicGeometry] notation:max "Ωᵈᴿ[" p "][" f "]" => RingedSpace.DeRham.form f p

end AlgebraicGeometry

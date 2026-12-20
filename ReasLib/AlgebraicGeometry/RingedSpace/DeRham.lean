/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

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

/-- The inverse-image coefficient sheaf `f⁻¹𝒪_S` of a morphism of ringed spaces. -/
abbrev coefficients (f : X ⟶ S) : TopCat.Sheaf CommRingCat.{u} X :=
  (TopCat.Sheaf.pullback CommRingCat.{u} f.hom.base).obj S.sheaf

/-- Modules over the inverse-image coefficient sheaf `f⁻¹𝒪_S`. -/
abbrev Modules (f : X ⟶ S) := SheafOfModules (TopCat.Sheaf.ringSheafOfComm (coefficients f))

/-- The morphism `f⁻¹𝒪_S ⟶ 𝒪_X` defining relative differential forms. -/
abbrev structureMap (f : X ⟶ S) : coefficients f ⟶ X.sheaf :=
  RingedSpace.Hom.inverseImageStructureSheafHomComm f

end AlgebraicGeometry.RingedSpace.DeRham

namespace AlgebraicGeometry

/-- The relative de Rham complex of a morphism of ringed spaces. -/
scoped[AlgebraicGeometry] notation:max "Ωᵈᴿ[" f "]" => RingedSpace.DeRham.complex f

/-- Relative differential `p`-forms of a morphism of ringed spaces. -/
scoped[AlgebraicGeometry] notation:max "Ωᵈᴿ[" p "][" f "]" => RingedSpace.DeRham.form f p

end AlgebraicGeometry

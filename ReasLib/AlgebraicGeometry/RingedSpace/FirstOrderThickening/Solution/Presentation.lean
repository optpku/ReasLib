/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.Solution.Split
public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.MapObstruction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.NewUpperShriek.Assignment

/-!
# Presentation chart of a square-zero identity-diagram ringed-space extension

A locally surjective polynomial evaluation arising from a commutative triangle
`E ⟶ i⁻¹𝒪_{X'} ⟶ 𝒪_X` presents `NL[f]` by the two-term complex of
`f⁻¹𝒪_S[E]`. The lift to `i⁻¹𝒪_{X'}` induces the conormal map `J / J² ⟶ 𝒢`
whose `Ext¹` class is the class of the extension.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf
open AlgebraicGeometry
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.RingedSpace.Thickening
open AlgebraicGeometry.RingedSpace.Thickening.Solution
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.NaiveCotangent
open TopologicalSpace
open scoped AlgebraicGeometry DerivedExt RingedSpaceDerivedPullback
open scoped CategoryTheory.Sheaf.FreeAlgebra

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Thickening
namespace Solution

variable {S X : RingedSpace.{u}} {f : X ⟶ S} {G : X.Modules}

/-- Evaluation `f⁻¹𝒪_S[E] ⟶ 𝒪_X` determined by an assignment of generators to `𝒪_X`. -/
abbrev eval (E : Sheaf (Opens.grothendieckTopology X) (Type u))
    (α : E ⟶ FreeAlgebra.Presentation.generators (inverseImageStructureSheafUnder f)) :
    FreeAlgebra.underlying
      ((TopCat.Sheaf.pullback CommRingCat.{u} f.hom.base).obj S.sheaf) E ⟶ X.sheaf :=
  (FreeAlgebra.evaluation (inverseImageStructureSheafUnder f) E α).right

/-- `eval` is the underlying ring map of free-algebra evaluation at `α`. -/
theorem eval_eq_evaluation (E : Sheaf (Opens.grothendieckTopology X) (Type u))
    (α : E ⟶ FreeAlgebra.Presentation.generators (inverseImageStructureSheafUnder f)) :
    eval E α = (FreeAlgebra.evaluation (inverseImageStructureSheafUnder f) E α).right := rfl

end Solution
end AlgebraicGeometry.RingedSpace.Thickening

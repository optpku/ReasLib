/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.AffineFamily.Refinement

/-!
# Base change of finite affine-family refinements

This leaf packages the componentwise compatibility data for a refinement to
be the base change of another refinement.  It remains independent of any
particular topology or descent theorem.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

noncomputable section

namespace AffineFamilyOver.Refinement

/-- A refinement between finite affine families is the base change of another
refinement, relative to chosen componentwise base-change identifications of
its source and target families. -/
structure IsBaseChangeOf {S T : Scheme.{u}} {p : T ⟶ S}
    {sourceS targetS : AffineFamilyOver S} {sourceT targetT : AffineFamilyOver T}
    (sourceBaseChange : AffineFamilyOver.IsBaseChangeOf p sourceS sourceT)
    (targetBaseChange : AffineFamilyOver.IsBaseChangeOf p targetS targetT)
    (refinementS : Refinement sourceS targetS)
    (refinementT : Refinement sourceT targetT) where
  /-- The target-index maps commute with the base-change index equivalences. -/
  index_compatible : ∀ j : Fin sourceS.n,
    targetBaseChange.indexEquiv (refinementS.toIndex j) =
      refinementT.toIndex (sourceBaseChange.indexEquiv j)
  /-- The induced morphism between componentwise categorical pullbacks. -/
  pullbackLift : ∀ j : Fin sourceS.n,
    Limits.pullback p (sourceS.map j) ⟶
      Limits.pullback p (targetS.map (refinementS.toIndex j))
  /-- Compatibility of the induced pullback lift with the projection to the new target. -/
  pullbackLift_fst : ∀ j : Fin sourceS.n,
    pullbackLift j ≫ Limits.pullback.fst p (targetS.map (refinementS.toIndex j)) =
      Limits.pullback.fst p (sourceS.map j)
  /-- Compatibility of the induced pullback lift with the projection to the old source chart. -/
  pullbackLift_snd : ∀ j : Fin sourceS.n,
    pullbackLift j ≫ Limits.pullback.snd p (targetS.map (refinementS.toIndex j)) =
      Limits.pullback.snd p (sourceS.map j) ≫ refinementS.lift j
  /-- After transport along the chosen chart isomorphisms, the displayed
refinement agrees with the induced pullback refinement. -/
  lift_compatible : ∀ j : Fin sourceS.n,
    HEq ((sourceBaseChange.componentIso j).hom ≫
      refinementT.lift (sourceBaseChange.indexEquiv j))
      (pullbackLift j ≫ (targetBaseChange.componentIso (refinementS.toIndex j)).hom)

variable {T T' : Scheme.{u}} [IsAffine T']

end AffineFamilyOver.Refinement

end

end AlgebraicGeometry

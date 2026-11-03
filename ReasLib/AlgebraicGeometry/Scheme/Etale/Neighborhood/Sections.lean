/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.ULift
public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.EtaleNeighborhood.Elementary

/-- The functor sending an elementary étale neighborhood to its underlying scheme. -/
def toScheme (S : Scheme.{u}) (s : S) : Elementary S s ⥤ Scheme.{u} :=
  ObjectProperty.ι (fun U : EtaleNeighborhood S s ↦ U.IsElementary) ⋙
    CategoryOfElements.π
      (Etale.forget S ⋙ FunctorToTypes.fromOverFunctor Scheme.forget s) ⋙
    Etale.forget S ⋙ Over.forget S

end AlgebraicGeometry.Scheme.EtaleNeighborhood.Elementary

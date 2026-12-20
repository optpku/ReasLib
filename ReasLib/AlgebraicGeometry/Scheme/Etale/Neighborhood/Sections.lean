/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.CommRingCat.ULift
public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood

/-!
# Underlying schemes of elementary étale neighbourhoods

The functor `EtaleNeighborhood.Elementary.toScheme` sends an elementary étale
neighbourhood to its underlying scheme and a pointed morphism to its underlying
scheme morphism. Composing its opposite with the global sections functor gives
restriction maps on global sections along refinements.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.EtaleNeighborhood.Elementary

/-- The functor sending an elementary étale neighborhood to its underlying scheme. -/
def toScheme (S : Scheme.{u}) (s : S) : Elementary S s ⥤ Scheme.{u} :=
  ObjectProperty.ι (fun U : EtaleNeighborhood S s ↦ U.IsElementary) ⋙
    Functor.Elements.π
      (Etale.forget S ⋙ FunctorToTypes.fromOverFunctor Scheme.forget s) ⋙
    Etale.forget S ⋙ Over.forget S

end AlgebraicGeometry.Scheme.EtaleNeighborhood.Elementary

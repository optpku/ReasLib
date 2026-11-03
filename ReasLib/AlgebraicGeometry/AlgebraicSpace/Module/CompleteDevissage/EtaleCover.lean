/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.CompleteDevissageOver
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemePullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Topology
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FieldFiber

/-!
# Affine étale covers with complete dévissages

After an affine étale pointed base change of a finite-type morphism of algebraic
spaces, a finite-type quasi-coherent module admits complete dévissages on a
finite family of étale schemes covering the distinguished fibre.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The scheme morphism `W ⟶ Y'` over `S` associated to an étale chart
`W → X ×_Y Y'`. -/
def schemeHomToBase {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (Y' : smallEtaleSite Y) (W : smallEtaleSite (Limits.pullback f Y'.hom)) :
    W.left.left ⟶ Y'.left.left :=
  (Yoneda.fullyFaithful.preimage
    (W.hom ≫ Limits.pullback.snd f Y'.hom :
      yoneda.obj W.left ⟶ yoneda.obj Y'.left)).left

namespace schemeHomToBase

end schemeHomToBase

namespace Modules

namespace pullbackToEtaleChart

end pullbackToEtaleChart

end Modules

end AlgebraicGeometry.AlgebraicSpace

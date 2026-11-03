/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.CompleteDevissageAtAmbientPoint
public import ReasLib.AlgebraicGeometry.Scheme.Module.CompleteDevissageAt
public import ReasLib.AlgebraicGeometry.Scheme.Module.OneStepDevissage.StandardShrinking

/-!
# Standard shrinkings of complete dévissages

This module assembles compatible standard shrinkings of all one-step stages of a
complete dévissage, both at ambient points and at points in the relevant fibre supports.
-/

@[expose] public section

open CategoryTheory Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The canonical comparison from a restricted pushforward to the pushforward of a
restriction. It is adjoint to pushing forward the restriction unit on the auxiliary
scheme, using the commutative square of the two open immersions. -/
def restrictPushforwardMap {Z Y : Scheme.{u}} (π : Z ⟶ Y) (G : Z.Modules)
    (U : Z.Opens) (V : Y.Opens) (e : U ≤ π ⁻¹ᵁ V) :
    ((pushforward π).obj G).restrict V.ι ⟶
      (pushforward (π.resLE V U e)).obj (G.restrict U.ι) :=
  ((restrictAdjunction V.ι).homEquiv _ _).symm
    ((pushforward π).map ((restrictAdjunction U.ι).unit.app G) ≫
      (pushforwardComp U.ι π).hom.app (G.restrict U.ι) ≫
      (pushforwardCongr (Scheme.Hom.resLE_comp_ι π e).symm).hom.app
        (G.restrict U.ι) ≫
      (pushforwardComp (π.resLE V U e) V.ι).inv.app (G.restrict U.ι))

namespace CompleteDevissageOver.Stage

end CompleteDevissageOver.Stage

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules.CompleteDevissageAtAmbientPoint

variable {S X : Scheme.{u}} {f : X ⟶ S} {F : X.Modules}
  [h_f : LocallyOfFiniteType f] [h_qc : F.IsQuasicoherent]
  [h_ft : F.IsFiniteType] {x : X}

namespace StandardShrinking

end StandardShrinking

end AlgebraicGeometry.Scheme.Modules.CompleteDevissageAtAmbientPoint

namespace AlgebraicGeometry.Scheme.Modules.CompleteDevissageAt

variable {S X : Scheme.{u}} {f : X ⟶ S} {F : X.Modules}
  [h_f : LocallyOfFiniteType f] [h_qc : F.IsQuasicoherent]
  [h_ft : F.IsFiniteType] {x : X}

namespace StandardShrinking

end StandardShrinking

end AlgebraicGeometry.Scheme.Modules.CompleteDevissageAt

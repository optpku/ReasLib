/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.OneStepDevissageAtAmbientPoint
public import ReasLib.AlgebraicGeometry.Scheme.Module.OneStepDevissage.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Pullback.ResidueField

/-!
# Base change of one-step dévissages at ambient fibre points

This module transports the distinguished points and fibre conditions of an
ambient-point one-step dévissage across a pointed affine base change.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.OneStepDevissageAtAmbientPoint

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {S S' : Scheme.{u}} {X : Over S} {F : X.left.Modules}
  [h_locallyOfFiniteType : LocallyOfFiniteType X.hom]
  [h_quasicoherent : F.IsQuasicoherent] [h_finiteType : F.IsFiniteType] {x : X.left}

section

variable (D : OneStepDevissageAtAmbientPoint X F x) (g : S' ⟶ S) (s' : S')
  (h_point : g s' = X.hom x) [h_affine : IsAffine S']
  [h_residue : IsIso (g.residueFieldMap s')]
  (x' : (CategoryTheory.Limits.pullback X.hom g : Scheme))
  (h_x_fst : pullback.fst X.hom g x' = x)
  (h_x_snd : pullback.snd X.hom g x' = s')
  (z' : (CategoryTheory.Limits.pullback D.toOneStepDevissage.Z.hom g : Scheme))
  (h_z_fst : pullback.fst D.toOneStepDevissage.Z.hom g z' = D.z)
  (h_z_snd : pullback.snd D.toOneStepDevissage.Z.hom g z' = s')
  (y' : (CategoryTheory.Limits.pullback D.toOneStepDevissage.Y.hom g : Scheme))
  (h_y_fst : pullback.fst D.toOneStepDevissage.Y.hom g y' = D.y)
  (h_y_snd : pullback.snd D.toOneStepDevissage.Y.hom g y' = s')

end

end AlgebraicGeometry.Scheme.Modules.OneStepDevissageAtAmbientPoint

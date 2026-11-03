/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.CompleteDevissageAtAmbientPoint
public import ReasLib.AlgebraicGeometry.Scheme.Module.CompleteDevissage.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.OneStepDevissageAtAmbientPoint.BaseChange

/-!
# Base change of complete dévissages at ambient points

This module transports complete dévissages with distinguished ambient points across
affine pointed base changes that induce isomorphisms on residue fields.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.CompleteDevissageAtAmbientPoint

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {S S' X : Scheme.{u}} {f : X ⟶ S} {F : X.Modules}
  [h_f : LocallyOfFiniteType f] [h_Fqc : F.IsQuasicoherent]
  [h_Fft : F.IsFiniteType] {x : X}

section

variable  (g : S' ⟶ S) (s' : S')
  (h_point : g s' = f x) [h_affine : IsAffine S']
  [h_residue : IsIso (g.residueFieldMap s')]
  (x' : (Limits.pullback f g : Scheme))
  (h_x_fst : pullback.fst f g x' = x)
  (h_x_snd : pullback.snd f g x' = s')

end

end AlgebraicGeometry.Scheme.Modules.CompleteDevissageAtAmbientPoint

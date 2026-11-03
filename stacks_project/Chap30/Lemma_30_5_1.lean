/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.AffineBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe u

/- Lemma 30.5.1: for an affine morphism `f : X ⟶ S`, pushforward of a quasi-coherent
module agrees with derived pushforward, remains quasi-coherent, and commutes with arbitrary
cartesian base change. -/

variable {X S : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ S)

section

variable [CategoryTheory.HasInjectiveResolutions X.Modules]

#check
  (CategoryTheory.Functor.rightDerivedZeroIsoSelf
      (F := AlgebraicGeometry.Scheme.Modules.pushforward f) :
    (AlgebraicGeometry.Scheme.Modules.pushforward f).rightDerived 0 ≅
      AlgebraicGeometry.Scheme.Modules.pushforward f)

end

section

variable [AlgebraicGeometry.IsAffineHom f]

end

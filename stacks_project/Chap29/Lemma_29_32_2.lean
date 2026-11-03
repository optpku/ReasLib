/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.MorphismDifferentials
public import Mathlib.AlgebraicGeometry.Scheme
import StacksCheckRecall

@[expose] public section

namespace AlgebraicGeometry

universe u

variable {X S : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ S)

/- Lemma 29.32.2: for a morphism of schemes `f : X ⟶ S`, morphisms from the sheaf of
relative differentials are naturally isomorphic to `S`-derivations of `𝒪_X`. -/

variable (F : AlgebraicGeometry.RingedSpace.Modules X.toSheafedSpace)
  (α : AlgebraicGeometry.RingedSpace.Hom.differentials f.toShHom ⟶ F)

/- The forward component sends `α` to its composite with the universal derivation. -/

end AlgebraicGeometry

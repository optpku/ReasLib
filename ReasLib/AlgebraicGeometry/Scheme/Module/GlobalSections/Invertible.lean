/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.PicardGroup
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Invertible
public import ReasLib.AlgebraicGeometry.Scheme.BaseChange.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic

/-!
# Global sections of invertible scheme modules

This module records descent of invertibility and of the evaluation pairing from
a trivial faithfully flat affine base change.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open TopologicalSpace
open scoped AlgebraicGeometry TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.GlobalSections

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))
variable (L : X.Modules)

end AlgebraicGeometry.Scheme.Modules.GlobalSections

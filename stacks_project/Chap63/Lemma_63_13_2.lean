/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.ProperSmoothCurve.ConstantZMod
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Hom
open CategoryTheory.Sheaf
open AlgebraicGeometry.Scheme.Etale

noncomputable section

universe u

/- Lemma 63.13.2: if `f : X ⟶ S` is a proper smooth morphism of schemes with
geometrically connected fibres of dimension `1` and `ℓ` is a prime number, then
each higher direct image of the constant sheaf of `ULift (ZMod ℓ)` is a
constructible abelian sheaf on the small étale site of `S`. -/


/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiAffine.Basic
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry

universe u

/- Definition 29.13.1: A morphism of schemes is quasi-affine when the inverse
image of every affine open of its target is a quasi-affine scheme. -/

#check (AlgebraicGeometry.QuasiAffineHom :
  ∀ {X S : Scheme.{u}}, (X ⟶ S) → Prop)


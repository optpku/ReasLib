/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic

@[expose] public section

/-!
# Finite-type ideal sheaves

This file records finite type for ideal-sheaf data in terms of finite generation on affine opens.
-/

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

/-- Ideal-sheaf data is of finite type when its ideal of sections is finitely generated on every
affine open. -/
def IsFiniteType (I : X.IdealSheafData) : Prop :=
  ∀ U : X.affineOpens, (I.ideal U).FG

end AlgebraicGeometry.Scheme.IdealSheafData

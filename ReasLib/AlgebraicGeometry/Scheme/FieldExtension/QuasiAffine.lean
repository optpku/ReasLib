/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.QuasiAffine
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Basic

@[expose] public section

open AlgebraicGeometry CommRingCat CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {X : Scheme.{u}} (f : X ⟶ Spec (of k))

end AlgebraicGeometry.Scheme.Hom

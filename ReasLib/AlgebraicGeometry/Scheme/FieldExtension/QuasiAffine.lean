/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.QuasiAffine
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Basic

/-!
# Quasi-affine schemes and field-extension base change

This module re-exports Mathlib's theory of quasi-affine schemes and the
construction of the pullback of a scheme over `Spec k` along
`Spec K ⟶ Spec k` for a field extension `K/k`. The base-change API
includes both projections and pullback of scheme modules.
-/

@[expose] public section

open AlgebraicGeometry CommRingCat CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {X : Scheme.{u}} (f : X ⟶ Spec (of k))

end AlgebraicGeometry.Scheme.Hom

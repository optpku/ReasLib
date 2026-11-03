/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import ReasLib.AlgebraicGeometry.GroupoidsOver.InfinitesimalDeformation.Functoriality

/-!
# Scalar extension of infinitesimal automorphism and tangent modules

An `S`-algebra map `A ⟶ B` induces a canonical comparison
`Inf_x(M) ⊗[A] B ⟶ Inf_y(M ⊗[A] B)`, where `y` is the restriction of the
fibre object `x` along `Spec.map v`. It also induces the tangent comparison
`T_x(M) ⊗[A] B ⟶ T_y(M ⊗[A] B)`. These maps are the adjuncts of `infMap`
and `tangentMap` along the extension/restriction-of-scalars unit.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

end AlgebraicGeometry.GroupoidsOver


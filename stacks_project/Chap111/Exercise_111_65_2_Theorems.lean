/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.IntersectionNumber
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Picard
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.GradedEquivariant.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension.ProperFlat
public import ReasLib.AlgebraicGeometry.Scheme.OverSpec
import StacksCheckRecall

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory Limits
open scoped AlgebraicGeometry

/- Exercise 111.65.2 (Theorems) (1): morphisms `X ⟶ Spec A` correspond to ring maps
`A ⟶ Γ(X, ⊤)` via the `Γ ⊣ Spec` adjunction. -/
@[stacks 0GYA] #check
  (AlgebraicGeometry.Scheme.homToSpecGlobalSectionsEquiv :
    ∀ (X : Scheme.{u}) (R : CommRingCat.{u}),
      (X ⟶ Spec R) ≃ (R ⟶ Γ(X, ⊤)))

/- Exercise 111.65.2 (Theorems) (2): on an affine scheme `X`, the cohomology of a
quasi-coherent module `ℱ` vanishes in positive degree. -/

/- Exercise 111.65.2 (Theorems) (3): for a field `k` and `0 < n`, the Picard group of
`P^n_k` is additively equivalent to `ℤ`, with `m` corresponding to `𝒪(m)`; this includes
`Pic(P^1_k)`. -/

/- Exercise 111.65.2 (Theorems) (4): the fibre-dimension function of a proper flat morphism
of finite presentation is locally constant; this includes proper flat morphisms to a
Noetherian base. -/

/- Exercise 111.65.2 (Theorems) (5): `𝔾ₘ`-equivariant quasi-coherent modules on a graded
affine scheme reconstruct from their graded global sections: the equivariant affine-tilde
counit is an isomorphism. -/

/- Exercise 111.65.2 (Theorems) (6): Bézout on `P^2_k`: the intersection number of the
twisting sheaves `𝒪(d)` and `𝒪(e)` equals `d * e`. -/


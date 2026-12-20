/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Affine functors of points over a base scheme

This file packages the `Γ ⊣ Spec` adjunction as a reusable equivalence for morphisms in
`Over (Spec R)`.
-/

@[expose] public section

open Opposite CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- Scheme morphisms from `X` to `Spec(R)` are equivalent to ring homomorphisms from `R` to
the global sections of `X`. -/
@[stacks 01I1 "scheme Gamma-Spec hom equivalence"]
noncomputable def homToSpecGlobalSectionsEquiv (X : Scheme.{u}) (R : CommRingCat.{u}) :
    (X ⟶ Spec R) ≃ (R ⟶ Γ(X, ⊤)) :=
  (ΓSpec.adjunction.homEquiv X (op R)).symm.trans (CategoryTheory.opEquiv _ _)

namespace OverSpec

/-- The affine scheme `Spec(A)` over `Spec(R)` induced contravariantly by `φ : R ⟶ A`. -/
@[stacks 01I1 "affine object over a spectrum"]
noncomputable abbrev affine {R A : CommRingCat.{u}} (φ : R ⟶ A) : Over (Spec R) :=
  Over.mk (Spec.map φ)

/-- The ring homomorphism `R ⟶ Γ(T, ⊤)` encoded by `T : Over (Spec R)`. -/
@[stacks 01I1 "base map on global sections"]
noncomputable def baseRingHom {R : CommRingCat.{u}} (T : Over (Spec R)) :
    R ⟶ Γ(T.left, ⊤) :=
  homToSpecGlobalSectionsEquiv T.left R T.hom

/-- A coordinate-ring homomorphism compatible with the two maps from the base ring. -/
@[stacks 01I1 "base-compatible coordinate-ring map"]
abbrev CompatibleRingHom {R A : CommRingCat.{u}} (φ : R ⟶ A) (T : Over (Spec R)) :=
  Under.mk φ ⟶ Under.mk (baseRingHom T)

end OverSpec
end AlgebraicGeometry.Scheme


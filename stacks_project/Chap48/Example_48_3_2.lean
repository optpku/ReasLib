/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.Affine.RightAdjoint

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

/- Example 48.3.2 (1): for a ring map `φ : A ⟶ B`, derived pushforward along
`Spec.map φ : Spec B ⟶ Spec A` corresponds to derived restriction of scalars under the
affine equivalences `D(B) ≃ D_QCoh(𝒪_(Spec B))` and `D(A) ≃ D_QCoh(𝒪_(Spec A))`. -/

/- Example 48.3.2 (2): the right adjoint of affine derived pushforward corresponds,
under affine derived global sections, to `RHom_A(B, -)`, represented by derived
coextension of scalars. -/

end AlgebraicGeometry.Scheme.DerivedQCoh

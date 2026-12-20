/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable.Coproduct
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Finite constant sheaves on the small étale slice

For an affine object `U`, a finite set is represented by the spectrum of the
finite product of the global section ring. The inverse sheaf map glues the labels
on the disjoint component cover, allowing different labels on disconnected tests.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme.Etale.ConstantFiniteRepresentation

variable {X : Scheme.{u}} (U : X.Etale) [IsAffine U.left]
variable (E : Type (u + 1)) [Finite E]

/-- The trivial finite cover is the spectrum of one copy of the affine ring per label. -/
def structureMap : Spec (.of (Fin (Nat.card E) → Γ(U.left, ⊤))) ⟶ U.left :=
  Spec.map (CommRingCat.ofHom (algebraMap Γ(U.left, ⊤)
    (Fin (Nat.card E) → Γ(U.left, ⊤)))) ≫ U.left.isoSpec.inv

variable {E} (labels : E ≃ Fin (Nat.card E))

end AlgebraicGeometry.Scheme.Etale.ConstantFiniteRepresentation

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.ExteriorAlgebra.Determinant.ScalarChange
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Adjunction

/-!
# Scalar extension for determinant constructions

For a ring homomorphism `R →+* S` and an `R`-module `M`, this module identifies the
extension of scalars of `M` in `ModuleCat` with the tensor product `S ⊗[R] M` by an
`S`-linear equivalence that is the identity on tensor representatives. This
identification makes the scalar actions explicit before applying exterior algebras.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

noncomputable section

universe u

namespace CanonicalRingDeterminant

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Identity on tensor representatives, isolating the bundled scalar actions
before applying exterior algebras. -/
def extendedTermEquiv (σ : R →+* S) (M : ModuleCat R) :
    -- Local instance justification (defeq pin): this tensor uses precisely the algebra structure induced by the supplied ring map.
    letI := σ.toAlgebra
    ((ModuleCat.extendScalars σ).obj M) ≃ₗ[S] S ⊗[R] M := by
  -- Local instance justification (defeq pin): match the tensor scalar action declared in the result type.
  letI := σ.toAlgebra
  exact
    { toFun := fun x ↦ x
      invFun := fun x ↦ x
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

end CanonicalRingDeterminant

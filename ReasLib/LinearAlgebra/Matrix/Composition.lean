/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Data/Matrix/Composition.lean
-/

module

public import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # Flattening nested matrix algebras indexed by finite ordinals
-/

@[expose] public section

/-- Nested `Fin`-indexed matrix algebras collapse to a single matrix algebra:
`Mₘ(Mₙ(R)) ≃ₐ[K] M_{m·n}(R)`. -/
def Matrix.compFinAlgEquiv (m n : ℕ) (R K : Type*) [CommSemiring K] [Semiring R]
    [Algebra K R] :
    Matrix (Fin m) (Fin m) (Matrix (Fin n) (Fin n) R) ≃ₐ[K]
      Matrix (Fin (m * n)) (Fin (m * n)) R :=
  (Matrix.compAlgEquiv (Fin m) (Fin n) R K).trans (Matrix.reindexAlgEquiv K R finProdFinEquiv)

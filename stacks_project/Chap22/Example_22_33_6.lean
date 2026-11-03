/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.Restriction.Derived.Adjunction
import StacksCheckRecall

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

variable {R : Type u} [CommRing R]
variable {A B : CochainDGAlgebra.{u, v} R}

/- Example 22.33.6 (0BYX) (1): evaluation at `1 ∈ B` identifies `RHom_B(B, -)` with
restriction along `φ : A ⟶ B`; deriving this isomorphism identifies right-derived Hom with
the concrete restriction localization lift. -/

/- Example 22.33.6 (0BYX) (2): the derived functor of `- ⊗_A B` is left adjoint to
restriction of scalars. -/

/- Example 22.33.6 (0BYX) (3): the preceding adjunction gives the functorial equivalence
`Hom(M ⊗ᴸ_A B, N) ≃ Hom(M, N_A)`. -/

/- Example 22.33.6 (0BYX) (4): restriction is canonically isomorphic to tensoring with the
regular `(B, A)`-bimodule, hence to `- ⊗ᴸ_B {}_B B_A`. -/


/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.ClosedImmersion.InternalHom.Tensor
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.RingedSpace.ModuleDerived

noncomputable section

universe u

/- Lemma 48.10.3: Let `i : Z ⟶ X` be a pseudo-coherent closed immersion.
Let `M ∈ D_QCoh(𝒪_X)` locally have Tor-amplitude in `[a, ∞)`, and let
`K ∈ D_QCoh⁺(𝒪_X)`. Then the canonical comparison
`RHom(𝒪_Z, K) ⊗ᴸ Li^*M ⟶ RHom(𝒪_Z, K ⊗ᴸ M)` is an isomorphism. -/


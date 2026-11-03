/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.Trace.GroupAlgebra.Centralizer
import StacksCheckRecall

@[expose] public section

open scoped MonoidAlgebra Ring

universe u v w x

/- Lemma 64.15.7. Let `P` be a `Λ[Γ]`-module, finite and projective as a
`Λ[G]`-module, and `γ ∈ Γ`. Then `Tr_Λ(γ, P)` equals
`#Z_γ · Tr_Λ^{Z_γ}(γ, P)`: the finite-projective trace
`traceNatural (smulEnd γ)` in `Λ♮` equals
`Nat.card (S.centralizer γ) • traceG (smulEndZ S γ)`. -/


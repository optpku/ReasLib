/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.Trace.Coinvariants

/-!
# Natural-number monoid extensions and their centralizer traces

The shared extension, scalar-restriction, and trace owners provide the extension API.
-/

universe u v w x

open Ring
open scoped MonoidAlgebra Ring

#check (NatMonoidExtension :
    ∀ (G : Type v) (Γ : Type w) [Group G] [Monoid Γ], Type (max v w))


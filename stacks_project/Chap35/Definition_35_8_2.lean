/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule
import StacksCheckRecall

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry

universe u

/- Definition 35.8.2 (1): the structure sheaf on the big standard `τ`-site sends
`T ⟶ S` to `Γ(T, 𝒪_T)`. -/

/- Definition 35.8.2 (2): the structure sheaf on the small Zariski site sends
`T ⟶ S` to `Γ(T, 𝒪_T)`. -/

/- Definition 35.8.2 (3): the structure sheaf on the small étale site sends
`T ⟶ S` to `Γ(T, 𝒪_T)`. -/

/- Definition 35.8.2 (4): a quasi-coherent module `F` on `S` determines the big-site
module sheaf whose value at `f : T ⟶ S` is `Γ(T, f^*F)`. -/

/- Definition 35.8.2 (5): a quasi-coherent module `F` on `S` determines the small
Zariski module sheaf whose value at `f : T ⟶ S` is `Γ(T, f^*F)`. -/

/- Definition 35.8.2 (6): a quasi-coherent module `F` on `S` determines the small étale
module sheaf whose value at `f : T ⟶ S` is `Γ(T, f^*F)`. -/


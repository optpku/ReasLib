/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.BoundednessDetection

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open AlgebraicGeometry.AlgebraicSpace.Modules
open CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open DerivedCategory.TStructure
open scoped DerivedExt CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

/- Proposition 75.29.3: on a quasi-compact quasi-separated algebraic space `X` over a
scheme `S`, for a perfect weak generator `G` of `D_QCoh(𝒪_X)` and `E` in `D_QCoh(𝒪_X)`,
bounded-above membership of `E` is equivalent to eventual vanishing of
`Hom(G⟦-i⟧, E)` and `Ext⁽i⁾(G, E)`, to `RHom_X(G, E)` and `RΓ(X, G^∨ ⊗ E)` lying in
`D^-(Z)`, to eventual vanishing of `H^i(X, G^∨ ⊗ E)`, and to the same Hom/Ext/RHom
criteria together with underived-dual-free tensor hypercohomology for every perfect
object of `D(𝒪_X)`. Source items (1)–(6) are TFAE indices 0–5; source (7) flattens to
indices 6–10 as Hom, Ext, RHom, tensor cohomology, and tensor RΓ. -/

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.Countability
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules CategoryTheory
open CategoryTheory.DerivedCategory
open scoped DerivedExt

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

/- Lemma 75.27.1 (1): if `X` is a quasi-compact and quasi-separated algebraic space over a
scheme `S` and `K` is an object of `D_QCoh(𝒪_X)` whose cohomology sheaves have countable
sections on affine schemes étale over `X`, then for every quasi-compact and quasi-separated
étale morphism `f : U ⟶ X` and every perfect object `E` of `D(𝒪_X)`, the hypercohomology
groups `H^i(U, K ⊗ᴸ E)` are countable. -/

/- Lemma 75.27.1 (2), Stacks tag 0CRU: under the same hypotheses, the groups
`Ext⁽i⁾(E|_U, K|_U)` are countable. -/

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

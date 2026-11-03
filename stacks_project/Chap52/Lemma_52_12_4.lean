/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap52.Proposition_52_12_3
public import ReasLib.AlgebraicGeometry.Scheme.AffineAlgebraization.AssociatedPoints
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules
open scoped ENat

noncomputable section

universe u

namespace AlgebraicGeometry.AffineAlgebraizationSetup

/- Lemma 52.12.4: let `I ⊆ 𝔞` be ideals of a Noetherian ring `A`, let
`U = Spec(A) ∖ V(𝔞)`, and let `F` be coherent on `U`. Assume that `A` is
`I`-adically complete and has a dualizing complex. If the reduced closure of every
associated point of `F` meeting `V(I)` outside `V(𝔞)` has local dimension greater
than `cd(A, I) + 1` along `V(𝔞)`, and every point whose closure meets `V(I)` only
inside `V(𝔞)` has stalk depth at least two, then the canonical map from
`H⁰(U, F)` to the inverse limit of `H⁰(U, F / I ^ (n + 1)F)` is bijective. -/

end AlgebraicGeometry.AffineAlgebraizationSetup

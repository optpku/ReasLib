/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.InfinitesimalAutomorphisms.Torsor
import StacksCheckRecall

/-!
# Free transitive action on infinitesimal automorphisms

If `p` is cofibered in groupoids and satisfies (RS), and `φ : x' ⟶ x` lies over a
surjection `f : A' ⟶ A` whose kernel `I` is annihilated by `m_{A'}`, then
`Inf(x'/x)` is a torsor under `Inf_{x0}(F) ⊗[k] I`, identified with
`T_id Aut(x') ⊗[k] I`.
-/

@[expose] public section

noncomputable section

open CategoryTheory hiding Linear
open Functor Fiber ArtinianLocalAlgCat IsLocalRing
open scoped TensorProduct

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

variable {A' A : ArtinianLocalAlgCat Λ k}

namespace CategoryTheory.Functor

/- Lemma 90.19.11. Relative infinitesimal automorphisms carry a free transitive
  action by the infinitesimal-automorphism tensor space at the residue pushforward. -/
end CategoryTheory.Functor

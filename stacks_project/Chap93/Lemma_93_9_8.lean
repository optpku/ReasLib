/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Stalk
import StacksCheckRecall

/-!
# Stalk functor of scheme deformation categories

Stacks 0DZM: a scheme `X` over `k` and a point `p` of `X` induce a natural
functor `Def_X ⟶ Def_{O_{X, p}}` of deformation categories.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor
open scoped BasedFunctor

noncomputable section

universe u

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

variable (X : Scheme.{u})
  (hX : X ⟶ Spec (CommRingCat.of (ArtinianLocalAlgCat.residue Λ k).carrier))
  [AlgebraicGeometry.Flat hX] (p : X)

/- Lemma 93.9.8
In Example 93.9.1 let `X` be a scheme over `k`. Let `p : X` be a point.
With `stalkDeformationCategory X hX p` as in Example 93.8.1, there is a
natural functor
`deformationCategory X hX ⥤ stalkDeformationCategory X hX p`
of deformation categories.
-/

end

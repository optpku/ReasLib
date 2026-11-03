/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.SmoothKernelPair
import StacksCheckRecall

/-!
# Smooth kernel-pair presentations

A smooth morphism `f : U ⟶ F` of categories cofibered in groupoids over
`ArtinianLocalAlgCat Λ k` yields a smooth kernel-pair groupoid, and if the
residue-fibre map is essentially surjective then the quotient morphism is an
equivalence.
-/

@[expose] public section

open CategoryTheory
open scoped BasedFunctor

universe u v

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

/- Lemma 90.26.1 (1): if `f : U ⟶ F` is a smooth morphism of categories cofibered in
groupoids over `ArtinianLocalAlgCat Λ k`, with `U` a set-valued functor, then the
kernel-pair groupoid `ofMorphism f` constructed in Lemma 90.25.2 is smooth. -/

/- Lemma 90.26.1 (2): if `f : U ⟶ F` is a smooth morphism of categories cofibered in
groupoids over `ArtinianLocalAlgCat Λ k` and the residue-fibre functor
`(toBasedFunctor f).fiberFunctor (residue Λ k)` is essentially surjective, then
`quotientMap f`, the morphism `[U/R] ⟶ F` of Lemma 90.25.3, is an equivalence. -/


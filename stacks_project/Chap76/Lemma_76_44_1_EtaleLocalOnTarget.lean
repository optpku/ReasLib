/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.EtaleLocal
public import stacks_project.Chap66.Definition_66_4_1_Points

/-!
# Étale locality on the target for morphisms of algebraic spaces

The morphism-level étale-local predicates and their specification API are
provided by the shared mathematical owner. The represented-scheme check uses
`ofOverMap` for the scheme-induced morphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MorphismProperty Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- The lift of a scheme-morphism property `P` that is étale local on the target
to a morphism of algebraic spaces over `S`: every represented pullback along an
étale morphism from a scheme to the target has the original property. -/
#check (AlgebraicGeometry.AlgebraicSpace.etaleLocalOnTarget :
  ∀ {S : Scheme.{u}} (P : MorphismProperty Scheme.{u})
    {X Y : AlgebraicSpace S} (f : X ⟶ Y),
 Prop)

/- A morphism of algebraic spaces has the étale-on-target lift of `P` if and
only if every represented pullback along an étale morphism from a scheme to the
target has property `P`. -/

/- A universal étale-on-target represented-pullback condition witnesses
`etaleLocalOnTarget P f`. -/

/- Under `etaleLocalOnTarget P f`, every étale-on-target represented pullback of
`f` has property `P` on the projection. -/

/- An étale-on-target represented pullback of a morphism with the lift of `P`
has property `P` on the projection. -/

/- For an isomorphism-invariant property `P` and a representable morphism, the
étale-on-target lift of `P` is equivalent to `P` holding on the chosen
represented pullback projections `hf.snd b`. -/

/- There is an étale morphism from a scheme to the target which is étale-locally
surjective, together with a represented pullback whose projection has property
`P`. -/
#check (AlgebraicGeometry.AlgebraicSpace.etaleLocalOnTarget.existsSurjectivePullback :
  ∀ {S : Scheme.{u}} (P : MorphismProperty Scheme.{u})
    {X Y : AlgebraicSpace S} (f : X ⟶ Y),
 Prop)

/- `existsSurjectivePullback P f` is the existence of a surjective étale scheme
pullback of `f` whose projection has property `P`. -/

/- A surjective étale scheme pullback of `f` whose projection has property `P`
witnesses `existsSurjectivePullback P f`. -/

/- A morphism satisfying `existsSurjectivePullback P f` admits a surjective
étale scheme pullback whose projection has property `P`. -/

/- If `X` and `Y` are representable, then some surjective étale scheme pullback
of the induced morphism of algebraic spaces has property `P` if and only if the
underlying scheme morphism has `P`. -/

end AlgebraicGeometry.AlgebraicSpace

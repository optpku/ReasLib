/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Flat
public import stacks_project.Chap66.Lemma_66_4_2_Comparison
public import stacks_project.Chap67.Lemma_67_37_4_Smooth

/-!
# Flat morphisms of algebraic spaces

A morphism of algebraic spaces is flat when every étale scheme square over it
has flat top arrow, in the sense of Stacks Definition 67.30.1 (1). Flatness at
a point is the presentation-wise germ condition of Definition 67.30.1 (2).
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry MorphismProperty

universe u v

namespace AlgebraicGeometry.AlgebraicSpace

/- Flatness at a point is the existence of an étale scheme presentation whose
top arrow is flat at a germ mapping to that point. -/

/- A morphism of schemes over `S`, viewed as a morphism of algebraic spaces, is
flat if and only if the underlying morphism of schemes is flat. -/

namespace Flat

/- Every base change of `f` along a morphism from a scheme is flat. -/
#check (AlgebraicGeometry.AlgebraicSpace.Flat.baseChangeOnSchemes :
  ∀ {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y), Prop)

/- Every base change of `f` along a morphism from an affine scheme is flat. -/
#check (AlgebraicGeometry.AlgebraicSpace.Flat.baseChangeOnAffineSchemes :
  ∀ {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y), Prop)

/- There is a surjective étale morphism from a scheme to `Y` along which the
base change of `f` is flat. -/

/- There is a surjective étale morphism `φ` from a scheme to `X` such that
`φ ≫ f` is flat. -/

/- Every étale scheme square over `f` has flat top arrow. -/
#check (AlgebraicGeometry.AlgebraicSpace.Flat.forallEtaleSquare :
  ∀ {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y), Prop)

/- There is an étale scheme square over `f` with surjective source cover and
flat top arrow. -/

/- There are Zariski coverings of `Y` and of the inverse images in `X` on which
the pieces of `f` are flat. -/

end Flat

end AlgebraicGeometry.AlgebraicSpace

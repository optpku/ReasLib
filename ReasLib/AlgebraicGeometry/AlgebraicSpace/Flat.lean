/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Locality.Criteria
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ZariskiCover.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.EtaleLocal.Flat

/-!
# Flat morphisms of algebraic spaces

The flatness class and its étale-square API are owned by `Morphism.Flat`.
Flatness is equivalent to pointwise flatness and can be tested after scheme
base change, on étale presentations, or on Zariski coverings.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry MorphismProperty

universe u v

namespace AlgebraicGeometry.AlgebraicSpace

namespace Flat

/-- Every base change of `f` along a morphism from a scheme is flat.
Stacks, Tag 03MM (3), `tex/spaces-morphisms.tex:5841–5842`. -/
abbrev baseChangeOnSchemes {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    Prop :=
  Locality.Criteria.forallScheme (@Flat S) f

/-- Every base change of `f` along a morphism from an affine scheme is flat.
Stacks, Tag 03MM (4), `tex/spaces-morphisms.tex:5843–5844`. -/
abbrev baseChangeOnAffineSchemes {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : Prop :=
  Locality.Criteria.forallAffine (@Flat S) f

/-- Every étale scheme square over `f` has flat top arrow.
Stacks, Tag 03MM (7), `tex/spaces-morphisms.tex:5850–5858`. -/
abbrev forallEtaleSquare {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    Prop :=
  Locality.Criteria.forallEtaleSquare (@AlgebraicGeometry.Flat) f

end Flat

end AlgebraicGeometry.AlgebraicSpace

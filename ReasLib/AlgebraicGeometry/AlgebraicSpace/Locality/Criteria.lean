/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.CategoryTheory.Sites.JointlySurjective
public import Mathlib.CategoryTheory.Sites.MorphismProperty
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.EtaleLocal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ZariskiCover.Basic

/-!
# Locality criteria for morphism properties of algebraic spaces

The criteria are predicates on an arbitrary morphism property. Scheme-square
criteria use a scheme property and its existing lift `AlgebraicSpace.etaleLocal`.
The TFAE theorems keep arbitrary base change separate from étale locality:
étale locality alone does not imply stability under arbitrary base change.

The scheme-square comparison is Stacks, Tag 03MJ,
`tex/spaces-morphisms.tex:4085–4217`. The base-change and Zariski refinements
abstract the arguments of Tags 040Y and 03MM,
`tex/spaces-morphisms.tex:4398–4461,5834–5876`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MorphismProperty Limits

universe u v

namespace AlgebraicGeometry.AlgebraicSpace.Locality.Criteria

/-- Every scheme base change has `P`.
Stacks, Tags 040Y (3), 03MM (3), `tex/spaces-morphisms.tex:4405–4406,5841–5842`. -/
def forallScheme {S : Scheme.{u}} (P : MorphismProperty (AlgebraicSpace S))
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop :=
  ∀ {Z : Over S} (g : ofOver Z ⟶ Y), P (pullbackAlongScheme.snd f g)

/-- Every affine-scheme base change has `P`.
Stacks, Tags 040Y (4), 03MM (4), `tex/spaces-morphisms.tex:4407–4408,5843–5844`. -/
def forallAffine {S : Scheme.{u}} (P : MorphismProperty (AlgebraicSpace S))
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop :=
  ∀ {Z : Over S} (g : ofOver Z ⟶ Y),
    AlgebraicGeometry.IsAffine Z.left → P (pullbackAlongScheme.snd f g)

/-- The universal étale scheme-square criterion is the existing canonical lift.
Stacks, Tag 03MJ (1), `tex/spaces-morphisms.tex:4097–4116`. -/
abbrev forallEtaleSquare {S : Scheme.{u}} (Q : MorphismProperty Scheme.{u})
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop :=
  etaleLocal Q f

/-- Some target cover for `K` has base-change projections with `P`.
Stacks, Tag 0CG1 (e), `additional-sources-1.md:194072–194073`, for smooth `K`;
the predicate itself makes sense for any precoverage. -/
def existsCoverOnTarget {S : Scheme.{u}} (P : MorphismProperty (AlgebraicSpace S))
    (K : Precoverage (AlgebraicSpace S)) {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : Prop :=
  ∃ 𝒰 : K.ZeroHypercover.{u} Y, ∀ i : 𝒰.I₀, P (pullback.snd f (𝒰.f i))

/-- Some source cover for `K` has composites with `P`.
Stacks, Tag 0CG1 (f), `additional-sources-1.md:194074–194075`, for étale `K`;
the predicate itself makes sense for any precoverage. -/
def existsCoverOnSource {S : Scheme.{u}} (P : MorphismProperty (AlgebraicSpace S))
    (K : Precoverage (AlgebraicSpace S)) {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : Prop :=
  ∃ 𝒰 : K.ZeroHypercover.{u} X, ∀ i : 𝒰.I₀, P (𝒰.f i ≫ f)

end AlgebraicGeometry.AlgebraicSpace.Locality.Criteria

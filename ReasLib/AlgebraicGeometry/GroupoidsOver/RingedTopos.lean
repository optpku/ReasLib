/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.Ring.Sheaf
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Topology
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.Algebra.Category.Ring.Sheaf.Internal
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell
public import ReasLib.CategoryTheory.Sites.Pushforward.SmallSectionsRing

/-!
# Small sections for morphisms of fibred groupoids

A fibred groupoid over a scheme carries an associated Grothendieck topology for
each standard topology on schemes. For a morphism of fibred groupoids, this
module defines the smallness condition on the types of compatible sections used
in pointwise pushforward. It requires that, for every type-valued sheaf on the
source and every object of the opposite target category, the sheaf diagram
indexed by the corresponding structured arrow category have a small type of
sections in the coefficient universe.

The condition follows if the opposite functor admits pointwise right Kan
extensions of all type-valued presheaves. Each such pointwise limit gives
smallness of the corresponding type of compatible sections.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory Functor Opposite
open FiberedCategoryOver.Groupoids
open scoped Bicategory MorphismOfTopoiIn
noncomputable section
universe u
namespace AlgebraicGeometry.GroupoidsOver
variable {S : Scheme.{u}}

/-- Compatible sections of actual type-valued sheaves along a fibred-groupoid morphism
are small in the coefficient universe. -/
class HasSmallAssociatedTypeSections {X Y : GroupoidsOver S} (f : X ⟶ Y)
    (τ : StandardTopology) : Prop where
  /-- Each sheaf-section diagram has a small type of compatible sections. -/
  small : ∀ F : Sheaf (X.associatedTopology τ) (Type u), ∀ Z : Y.totalᵒᵖ,
    Small.{u} (StructuredArrow.proj Z (toFunctor f).op ⋙ F.obj).sections

/-- The section-size condition supplies smallness of every actual sheaf diagram. -/
instance associatedTypeSections_small {X Y : GroupoidsOver S} (f : X ⟶ Y)
    (τ : StandardTopology) [h : HasSmallAssociatedTypeSections f τ] :
    ∀ F : Sheaf (X.associatedTopology τ) (Type u), ∀ Z : Y.totalᵒᵖ,
      Small.{u} (StructuredArrow.proj Z (toFunctor f).op ⋙ F.obj).sections :=
  h.small

/-- Right Kan extensions of all presheaves imply the section-size condition for sheaves. -/
instance hasSmallAssociatedTypeSections_of_hasPointwiseRightKanExtension
    {X Y : GroupoidsOver S} (f : X ⟶ Y) (τ : StandardTopology)
    [∀ P : X.totalᵒᵖ ⥤ Type u, (toFunctor f).op.HasPointwiseRightKanExtension P] :
    HasSmallAssociatedTypeSections f τ where
  small F Z := (Limits.Types.hasLimit_iff_small_sections
    (StructuredArrow.proj Z (toFunctor f).op ⋙ F.obj)).mp inferInstance

section SmallSections
variable {X Y : GroupoidsOver S} (f : X ⟶ Y) (τ : StandardTopology)
variable [HasSmallAssociatedTypeSections f τ]

end SmallSections

end AlgebraicGeometry.GroupoidsOver

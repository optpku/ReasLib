/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap65.Definition_65_12_1_Subspace
public import stacks_project.Chap78.Lemma_78_17_1_Restriction
public import stacks_project.Chap94.Definition_94_16_4_Smooth
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Restriction.LocallyClosed

/-!
# Restriction of a groupoid in algebraic spaces to a subspace

A locally closed subspace `Z ⊂ U` of the object space of a groupoid `G` in
algebraic spaces determines an object `overObj G Z` over the same base, an
inclusion `overι G Z`, and the restricted groupoid `restrict G Z` together with
its canonical morphism `restrictHom G Z`. Smoothness of the restriction requires
invariance of `Z`, so that `R_Z` identifies with the inverse images of `Z` along
`s` and `t`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.OpenSubspace

/- The locally closed subspace underlying an open subspace. -/

/- The inclusion of `toLocallyClosed W` is the open inclusion of `W`. -/

/- The underlying algebraic space of `toLocallyClosed W` is that of `W`. -/

end AlgebraicGeometry.AlgebraicSpace.OpenSubspace

namespace AlgebraicGeometry.AlgebraicSpace.ClosedSubspace

/- The locally closed subspace underlying a closed subspace. -/

/- The inclusion of `toLocallyClosed C` is the closed inclusion of `C`. -/

/- The underlying algebraic space of `toLocallyClosed C` is that of `C`. -/

end AlgebraicGeometry.AlgebraicSpace.ClosedSubspace

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

/-- An open subspace `W ⊂ U` is invariant under a groupoid when the restriction of `t` to
the inverse image of `W` along `s` factors through `W.ι`. -/
abbrev IsOpenInvariant {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (W : OpenSubspace G.U.left) : Prop :=
  CategoryTheory.Morphism.IsForwardInvariant G.s.left G.t.left W.ι

/-- Open invariance unfolds to a factoring of the restricted target map through `W`. -/
theorem isOpenInvariant_iff {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (W : OpenSubspace G.U.left) :
    G.IsOpenInvariant W ↔
      ∃ h : Limits.pullback W.ι G.s.left ⟶ W.X,
        h ≫ W.ι = Limits.pullback.snd W.ι G.s.left ≫ G.t.left :=
  Iff.rfl

/-- A locally closed subspace `Z ⊂ U` is invariant under a groupoid when the inverse images
of `Z` along `t` and `s` agree as objects over the arrow space. -/
abbrev IsLocallyClosedInvariant {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (Z : LocallyClosedSubspace G.U.left) : Prop :=
  CategoryTheory.Morphism.IsPullbackInvariant G.s.left G.t.left Z.ι

/-- Locally closed invariance unfolds to a commuting isomorphism of inverse images. -/
theorem isLocallyClosedInvariant_iff {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (Z : LocallyClosedSubspace G.U.left) :
    G.IsLocallyClosedInvariant Z ↔
      ∃ e : Limits.pullback Z.ι G.t.left ≅ Limits.pullback Z.ι G.s.left,
        e.hom ≫ Limits.pullback.snd Z.ι G.s.left = Limits.pullback.snd Z.ι G.t.left :=
  Iff.rfl

/- For an open subspace, open invariance is equivalent to locally closed invariance of the
underlying locally closed subspace. -/

/- The locally closed subspace `Z ⊂ U` viewed as an object of `Over B` with structure map
`Z.ι ≫ G.U.hom`. -/
#check (AlgebraicGeometry.GroupoidAlgebraicSpace.overObj : ∀ {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    (Z : LocallyClosedSubspace G.U.left) ,
    Over B)

/- The structure morphism of `overObj G Z` is `Z.ι ≫ G.U.hom`. -/
#check (AlgebraicGeometry.GroupoidAlgebraicSpace.overObj_hom : ∀ {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (Z : LocallyClosedSubspace G.U.left) ,
    (overObj G Z).hom = Z.ι ≫ G.U.hom)

/- The underlying algebraic space of `overObj G Z` is `Z.X`. -/
#check (AlgebraicGeometry.GroupoidAlgebraicSpace.overObj_left : ∀ {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (Z : LocallyClosedSubspace G.U.left) ,
    (overObj G Z).left = Z.X)

/- The inclusion `Z ⊂ U` as a morphism of objects over `B`. -/
#check (AlgebraicGeometry.GroupoidAlgebraicSpace.overι : ∀ {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
    (Z : LocallyClosedSubspace G.U.left) ,
    overObj G Z ⟶ G.U)

/- The underlying morphism of algebraic spaces of `overι G Z` is `Z.ι`. -/
#check (AlgebraicGeometry.GroupoidAlgebraicSpace.overι_left : ∀ {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) (Z : LocallyClosedSubspace G.U.left) ,
    (overι G Z).left = Z.ι)

/- Restriction of a groupoid in algebraic spaces to a locally closed subspace of its object
space. -/

/- The restricted groupoid is the pullback of `G` along `overι G Z`. -/

/- The object space of the restriction is `overObj G Z`. -/

/- The arrow space of the restriction is the pullback of the underlying pre-relation along
`overι G Z`. -/

/- The canonical morphism of groupoids from the restriction to the original groupoid. -/

/- The object component of `restrictHom G Z` is `overι G Z`. -/

/- The arrow component of `restrictHom G Z` is the canonical pullback projection. -/

/- Restriction of a smooth groupoid to an `R`-invariant locally closed subspace remains
smooth. Invariance is required: without it the restricted source need not be smooth. -/

/- Restriction of a smooth groupoid to an `R`-invariant open subspace remains smooth. -/

/- The source square of `restrictHom G Z` is cartesian if and only if `Z` is locally closed
invariant. -/

/- If `Z` is locally closed invariant, the source square of `restrictHom G Z` is cartesian. -/

/- If `Z` is locally closed invariant, the underlying algebraic-space source square of
`restrictHom G Z` is cartesian. -/

/- If `Z` is locally closed invariant, the underlying algebraic-space target square of
`restrictHom G Z` is cartesian. -/

/- If `Z` is locally closed invariant, the restricted arrow space identifies with the inverse
image of `Z` along the source map. -/

/- The comparison isomorphism to `s⁻¹(Z)` commutes with the maps to `G.R`. -/

/- The comparison isomorphism to `s⁻¹(Z)` recovers the restricted source map. -/

/- If `Z` is locally closed invariant, the restricted arrow space identifies with the inverse
image of `Z` along the target map. -/

/- The comparison isomorphism to `t⁻¹(Z)` commutes with the maps to `G.R`. -/

/- The comparison isomorphism to `t⁻¹(Z)` recovers the restricted target map. -/

end AlgebraicGeometry.GroupoidAlgebraicSpace

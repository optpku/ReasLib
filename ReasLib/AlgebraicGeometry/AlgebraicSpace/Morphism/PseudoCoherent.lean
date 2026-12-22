/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.EtaleLocal
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.PseudoCoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.EtaleLocalAt
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.EtaleLocal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.SourceLocus

/-!
# Pseudo-coherent morphisms of algebraic spaces

A morphism of algebraic spaces is pseudo-coherent when every étale scheme square
over it has pseudo-coherent top arrow. Pointwise pseudo-coherence is
pseudo-coherence after restriction to an open subspace neighbourhood.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- A morphism `f : X ⟶ Y` of algebraic spaces over `S` is pseudo-coherent if
every commutative square with étale vertical arrows from schemes has
pseudo-coherent top arrow. -/
class PseudoCoherent {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    Prop where
  /-- Every étale scheme square over `f` has pseudo-coherent top arrow. -/
  of_etale {U V : Over S} (a : yoneda.obj U ⟶ X.functorOfPoints)
      (b : yoneda.obj V ⟶ Y.functorOfPoints) (h : U ⟶ V)
      (ha : (over (@AlgebraicGeometry.Etale)).presheaf a)
      (hb : (over (@AlgebraicGeometry.Etale)).presheaf b)
      (w : a ≫ f = yoneda.map h ≫ b) :
    AlgebraicGeometry.PseudoCoherent h.left

/-- A morphism of algebraic spaces is pseudo-coherent if and only if every
commutative square with étale vertical arrows from schemes has pseudo-coherent
top arrow. -/
theorem pseudoCoherent_iff {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) :
    PseudoCoherent f ↔
      ∀ {U V : Over S} (a : yoneda.obj U ⟶ X.functorOfPoints)
        (b : yoneda.obj V ⟶ Y.functorOfPoints) (h : U ⟶ V),
        (over (@AlgebraicGeometry.Etale)).presheaf a →
          (over (@AlgebraicGeometry.Etale)).presheaf b →
            a ≫ f = yoneda.map h ≫ b →
              AlgebraicGeometry.PseudoCoherent h.left :=
  ⟨fun hf ↦ hf.of_etale, fun hf ↦ ⟨hf⟩⟩

namespace PseudoCoherent

/-- An étale scheme square over a pseudo-coherent morphism of algebraic spaces
has pseudo-coherent top arrow. -/
theorem spec {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    [PseudoCoherent f] {U V : Over S} (a : yoneda.obj U ⟶ X.functorOfPoints)
    (b : yoneda.obj V ⟶ Y.functorOfPoints) (h : U ⟶ V)
    (ha : (over (@AlgebraicGeometry.Etale)).presheaf a)
    (hb : (over (@AlgebraicGeometry.Etale)).presheaf b)
    (w : a ≫ f = yoneda.map h ≫ b) : AlgebraicGeometry.PseudoCoherent h.left :=
  PseudoCoherent.of_etale a b h ha hb w

end PseudoCoherent

/-- A morphism of algebraic spaces is pseudo-coherent if and only if it has the
étale-local lift of scheme-level pseudo-coherence. -/
theorem pseudoCoherent_iff_etaleLocal {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) :
    PseudoCoherent f ↔
      etaleLocal
        (@AlgebraicGeometry.PseudoCoherent : MorphismProperty Scheme.{u}) f :=
  pseudoCoherent_iff f

namespace PseudoCoherentAt

end PseudoCoherentAt

end AlgebraicGeometry.AlgebraicSpace

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.MorphismProperty
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.Construction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.InverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocalAtTarget.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.OpenImmersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.Smooth
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Syntomic.Smooth
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Monomorphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.Openness
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth.Composition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat.Composition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat.UniversallyOpen
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocallyOfFinitePresentation.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocallyOfFinitePresentation.Composition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Syntomic.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Syntomic.Stability
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Syntomic.UniversallyOpen

/-!
# Target loci of morphism properties of algebraic spaces

The union of good target opens defines a candidate locus for any morphism property.
For a property local on the target in the fppf, syntomic, smooth, or étale topology,
this locus is good and commutes with base changes admitted by that topology.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicSpace Limits TopologicalSpace

universe u v

namespace AlgebraicGeometry.AlgebraicSpace

private theorem targetLocus_of_isPullback {S : Scheme.{u}}
    {P : MorphismProperty (AlgebraicSpace S)} {K : Precoverage (AlgebraicSpace S)}
    [P.IsLocalAtTarget K] {X Y X' Y' : AlgebraicSpace S}
    {f : X ⟶ Y} {g : Y' ⟶ Y} {a : X' ⟶ X} {f' : X' ⟶ Y'}
    (sq : IsPullback a f' f g) (hg : K.morphismProperty g) (hf : P f) : P f' := by
  obtain ⟨R, hR, hg⟩ := hg
  rw [← P.cancel_left_of_respectsIso sq.isoPullback.inv, sq.isoPullback_inv_snd]
  exact MorphismProperty.IsLocalAtTarget.pullbackSnd hR hg hf

end AlgebraicGeometry.AlgebraicSpace

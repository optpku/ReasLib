/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SmallSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Atlas.Input
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Subspace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Reduced
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! # Represent the actual closed-image inclusion on every scheme test

Pull back the original atlas, then pull back the explicit closed subscheme
of that atlas. Its scheme-theoretic image in the test scheme is the
explicit kernel-ideal subscheme. Effective étale descent identifies this
fixed scheme and its fixed comparison map with the desired fibre product.

Unlike taking the reduced inverse image of the support on an arbitrary
test scheme, this retains nilpotents introduced by non-étale base change.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open TopologicalSpace Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ReducedClosed.Immersion


variable {S : Scheme.{u}} (X : AlgebraicSpace S) 
    {T : Over S} (g : yoneda.obj T ⟶ X.functorOfPoints)

/-- Atlas of the test scheme, supplied by the original X atlas representation. -/
def testAtlas : Over S :=
  (AtlasInput.representableEtale X).rep.pullback g

/-- The projection from the test atlas to the ambient atlas. -/
def toInputAtlas : testAtlas X g ⟶ AtlasInput.scheme X :=
  (AtlasInput.representableEtale X).rep.fst' g

/-- The projection from the test atlas to the test scheme. -/
def toTest : testAtlas X g ⟶ T :=
  (AtlasInput.representableEtale X).rep.snd g

end AlgebraicGeometry.AlgebraicSpace.ReducedClosed.Immersion


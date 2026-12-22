/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IsoOverOpen
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.LocallyOfFiniteType.IsoOverOpen
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.AffinePresentation
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.AffineTypes
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Affine
public import ReasLib.RingTheory.AdicCompletion.RigEtale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Noetherian
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.QuasiCompact

/-!
# Completion and base change

Base change preserves the categories of locally finite type algebraic spaces
isomorphic over an open complement and locally Noetherian rig-étale formal
spaces. The canonical comparison between completing a base change and base
changing a completion is invertible.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace CategoryTheory.Limits Opposite
open TopologicalSpace TypeCat

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace completionAlong

private theorem isIsoOverOpen_of_factors {S : Scheme.{u}}
    {X Y U V : AlgebraicSpace S} (f : X ⟶ Y) (ι : U ⟶ Y) (ι' : V ⟶ Y)
    [IsOpenImmersion ι] [IsOpenImmersion ι'] (j : U ⟶ V) (hj : j ≫ ι' = ι)
    (hf : IsIsoOverOpen f ι') : IsIsoOverOpen f ι := by
  let p := openInverseImage_isPullback f ι
  let q := openInverseImage_isPullback f ι'
  let a := q.lift (openInverseImageι f ι) (openInverseImageTo f ι ≫ j)
    (by rw [Category.assoc, hj]; exact p.w)
  have outer : IsPullback (a ≫ openInverseImageι f ι')
      (openInverseImageTo f ι) f (j ≫ ι') := by
    rw [show a ≫ openInverseImageι f ι' = openInverseImageι f ι from
      q.lift_fst _ _ _, hj]
    exact p
  have w : a ≫ openInverseImageTo f ι' = openInverseImageTo f ι ≫ j :=
    q.lift_snd _ _ _
  exact (outer.of_right w q).isIso_snd_of_isIso hf

end completionAlong

end AlgebraicGeometry.AlgebraicSpace

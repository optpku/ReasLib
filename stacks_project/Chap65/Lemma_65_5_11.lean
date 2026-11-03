/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.MorphismProperty.Representable.PresheafDiagonal
public import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation.Limits
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.MorphismProperty.Local
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

universe u v

variable  
  (P : MorphismProperty Scheme.{u})
  [P.IsStableUnderBaseChange] [P.IsLocalAtTarget Scheme.fppfPrecoverage]

/- Lemma 65.5.11: for a presheaf of sets on the chosen fppf-site slice, if every
pairwise pullback of Yoneda sections is representable and its comparison to the
product has the scheme morphism property `P`, then the diagonal is representable
and has `P`. The property `P` is stable under base change and fppf local on the base.
The property on the slice is pulled back along its actual functor to schemes. -/


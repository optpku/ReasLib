/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.Abelian
public import ReasLib.CategoryTheory.Sites.Topos.Continuous
public import ReasLib.CategoryTheory.Sites.WeaklyContractible

/-!
# Sections of pro-étale inverse images

The adjunction unit gives a canonical comparison from sections of an abelian
sheaf to sections of its inverse image on a base change. For a closed immersion,
this comparison is an isomorphism on affine weakly contractible objects whose
points specialize into the base change.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
open Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProEt

variable {Z X : Scheme.{u}} (i : Z ⟶ X)
variable [HasSheafify (topology X) AddCommGrpCat.{u + 1}]
variable [HasSheafify (topology Z) AddCommGrpCat.{u + 1}]
variable [∀ P : X.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1},
  (smallProetalePullback i).op.HasLeftKanExtension P]

end AlgebraicGeometry.Scheme.ProEt

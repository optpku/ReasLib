/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.TangentSpace
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry ArtinianLocalAlgCat
open AlgebraicGeometry.GroupoidsOver.Predeformation
open scoped Bicategory

noncomputable section

universe u

/- Lemma 98.8.1: for an algebraic stack over a locally Noetherian scheme admitting
a smooth surjective atlas locally of finite type over the base, the tangent space
and the infinitesimal automorphism space of its predeformation category at any
finite-type field-valued object are finite-dimensional over the residue field. -/


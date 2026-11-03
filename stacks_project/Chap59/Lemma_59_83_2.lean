/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap59.Lemma_59_83_4_Statements
public import stacks_project.Chap59.Theorem_59_82_7_Gabber_Restrict
public import stacks_project.Chap59.Lemma_59_80_9_Pullback
public import ReasLib.CategoryTheory.Sites.LocallyConstant.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.Data.ZMod.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Curve.Constant
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Etale
open CategoryTheory.Sheaf

noncomputable section

universe u

namespace AlgebraicGeometry.Etale.TorsionOnCurve

/-- The constant sheaf of abelian groups on `X.smallEtaleTopology` with value
`ULift.{u} (ZMod ell)`. -/
public noncomputable abbrev constantZModSheaf (X : Scheme.{u})
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}] (ell : ℕ) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  CategoryTheory.constantZModSheaf.{_, _, u} X.smallEtaleTopology ell

end AlgebraicGeometry.Etale.TorsionOnCurve

/- Lemma 59.83.2. On a smooth separated finite-type scheme of dimension at most
one over an algebraically closed field, constant prime cyclic coefficients
satisfy statements (1)–(8). -/


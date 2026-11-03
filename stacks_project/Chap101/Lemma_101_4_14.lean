/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Unramified
public import ReasLib.AlgebraicGeometry.AlgebraicStack.DeligneMumford.Atlas
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Separation.Atlas
import StacksCheckRecall

/-!
# Unramified or locally quasi-finite fppf covers imply DM or quasi-DM

A surjective, flat, locally finitely presented morphism from an algebraic
space to an algebraic stack that is unramified (equivalently étale) implies
the target is DM, and the locally quasi-finite case implies quasi-DM.
-/

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

/- Lemma 101.4.14 (1): Let `X` be an algebraic stack. Let `W` be an algebraic
space, and let `f : W.toGroupoids ⟶ X` be a surjective, flat, locally finitely
presented morphism. If `f` is unramified (i.e., étale, i.e., `X` is
Deligne-Mumford), then `X` is DM. -/

/- Lemma 101.4.14 (2): Let `X` be an algebraic stack. Let `W` be an algebraic
space, and let `f : W.toGroupoids ⟶ X` be a surjective, flat, locally finitely
presented morphism. If `f` is locally quasi-finite, then `X` is quasi-DM. -/


/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.RestrictionTopos
import StacksCheckRecall

/-! # Étale restriction and inverse image on the source small site

@stack 03LP
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

/- Lemma 66.18.11. Étale postcomposition is cocontinuous and continuous, induces the canonical
small étale morphism of topoi, and computes inverse-image sections by restriction. -/


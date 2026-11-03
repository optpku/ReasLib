/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Limit.FiniteLocallyFree
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Limit.Invertible
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.MonoidalCategory

universe u

/- Lemma 70.7.3 (1): a finite locally free module on a directed inverse limit of
quasi-compact, absolutely quasi-separated algebraic spaces with affine transition maps descends
to a finite locally free module at some stage. -/

/- Lemma 70.7.3 (2): an invertible module on a directed inverse limit of
quasi-compact, absolutely quasi-separated algebraic spaces with affine transition maps descends
to an invertible module at some stage. -/


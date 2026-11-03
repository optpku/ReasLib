/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CycleGroup.FlatPullback.BaseChange

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits AlgebraicGeometry.AlgebraicSpace.Hom

universe u

/- Lemma 82.11.1. Flat pullback commutes with proper pushforward on cycles
in a cartesian square of good algebraic spaces; the base-changed morphisms
are proper and flat of the same relative dimension, respectively. -/


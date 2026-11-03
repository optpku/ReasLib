/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.ChernClass.ProjectiveRelation

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Hom
open AlgebraicGeometry.AlgebraicSpace.IntersectionTheory
open scoped BigOperators

universe u

/- Lemma 82.28.1: For a finite locally free module of any finite rank, the
normalized Chow cap maps satisfying the alternating tautological projective
relation exist uniquely on every good test space. These maps are the cap actions
of the operational Chern classes, as identified by the checks below. -/


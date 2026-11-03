/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.Correspondence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ZariskiCover.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ZariskiSite.Opens
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace TopologicalSpace

universe u w

/- Lemma 66.4.8 (1): the rule `X' ↦ |X'|` is an inclusion-preserving bijection between
open subspaces of an algebraic space `X` and opens of the topological space `|X|`. -/

/- Lemma 66.4.8 (1): inclusion of point sets is equivalent to factorization over `X`. -/

/- Lemma 66.4.8 (2): a family of open subspaces of `X` is a Zariski covering if and only
if `|X| = ⋃ |Xᵢ|`. -/

/- Lemma 66.4.8 (3): the small Zariski site `X_Zar` is canonically identified with the
opens site of `|X|` associated to `Opens.grothendieckTopology`. -/

/- Lemma 66.4.8 (3): the canonical comparison also identifies the covering topologies. -/


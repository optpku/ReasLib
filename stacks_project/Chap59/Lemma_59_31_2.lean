/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SectionSupport
import StacksCheckRecall

open CategoryTheory Opposite
open AlgebraicGeometry

universe u

@[expose] public section

/- Lemma 59.31.2 (1): an abelian étale-sheaf section has a largest Zariski open
on which its restriction vanishes. -/

/- Lemma 59.31.2 (2): vanishing after an étale map is equivalent to its image
lying in the largest vanishing open. -/

/- Lemma 59.31.2 (3): the geometric germ vanishes exactly at geometric points
lying in the largest vanishing open. -/


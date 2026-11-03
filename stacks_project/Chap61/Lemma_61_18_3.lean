/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.ProEtale.Lifting
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory Scheme

universe u v

@[expose] public section

/- Lemma 61.18.3: a geometric point of a scheme lifts through some member of
any indexed pro-étale covering family, with the same source field. -/


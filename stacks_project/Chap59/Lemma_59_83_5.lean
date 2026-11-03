/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Curve.FinitePushforward
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.Sheaf
open AlgebraicGeometry.Scheme.Etale.CurveCohomology

noncomputable section

universe u

/- Lemma 59.83.5: the eight étale cohomological properties of a locally torsion
abelian sheaf on a separated curve over an algebraically closed field are preserved
by finite pushforward. -/


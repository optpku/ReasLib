/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.LowerShriek.ConstructibleAffineLine
import StacksCheckRecall

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Functor
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale

universe u

/- Lemma 63.14.4. For an affine scheme and a Noetherian coefficient ring, the
compact-support derived pushforward of a constructible torsion étale module sheaf
along the relative affine-line projection has constructible cohomology sheaves. -/


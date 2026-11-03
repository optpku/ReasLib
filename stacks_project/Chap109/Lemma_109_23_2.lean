/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.ContractionUniqueness
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Spaces.Curves

noncomputable section

universe u

/- Lemma 109.23.2: A compatible fibre isomorphism of contraction targets extends
over an open neighbourhood when the first fibre morphism has structure-sheaf
pushforward isomorphism and vanishing first higher direct image. -/


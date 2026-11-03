/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.HyperplaneSection
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory

noncomputable section

universe u

/- Lemma 33.35.3: over an infinite field, a coherent module on positive-dimensional
projective space admits a nonzero tautological section whose hyperplane-section complex is
short exact. -/


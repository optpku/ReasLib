/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Regularity.HyperplaneSection
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory

noncomputable section

universe u

/- Lemma 33.35.9: in the hyperplane-section setup, if a coherent module sheaf on standard
projective `n`-space is `m`-regular, then its transported restriction is `m`-regular on standard
projective `(n - 1)`-space. -/


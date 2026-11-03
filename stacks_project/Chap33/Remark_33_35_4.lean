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

universe u

/- Remark 33.35.4: over an infinite field, a finite family of coherent modules on a
positive-dimensional projective space admits one common nonzero hyperplane section for which
all the canonical hyperplane-section sequences are short exact. -/


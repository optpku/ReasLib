/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Intersection.Positivity
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 33.45.9: Let `k` be a field, let `X` be proper over `k`, let `Z ⊆ X` be a closed
subscheme of dimension `d`, and let `L : Fin d → X.Modules` be a family of ample invertible
modules. Then the intersection number of the family with `Z` is strictly positive. -/


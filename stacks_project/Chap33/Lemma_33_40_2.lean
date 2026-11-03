/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Branch

@[expose] public section

open CategoryTheory

universe u

/- Lemma 33.40.2: Let `K/k` be a field extension, let `X` be a locally
algebraic `k`-scheme, and let `y` be a point of `X_K`. The geometric branch
number of `X_K` at `y` equals that of `X` at the canonical image of `y`. -/


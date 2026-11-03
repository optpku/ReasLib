/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Curve.Degree.BaseChange
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 33.44.2: for a field extension `k'/k`, the degree of a finite locally free module of
constant rank on a proper scheme of dimension at most one is unchanged by base change to `k'`. -/


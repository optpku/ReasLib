/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Determinant.Pullback
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Remark 36.39.2: derived pullback preserves perfect objects of Tor-amplitude in `[-1, 0]`
and admits compatible determinant constructions, including the determinant-line comparison,
rank-zero preservation, and compatibility of canonical sections. -/


/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.VonNeumann
import StacksCheckRecall

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory
open scoped ZFSet

/- Lemma 3.9.2. Every set of set-presented schemes is contained in a limit level `V_α`
whose full scheme subcategory represents all schemes within the prescribed size bound
and detects countable limits and colimits with isomorphic canonical comparison maps. -/


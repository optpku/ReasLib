/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.Coherence
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Etale

universe u

/- Remark 63.3.14 (1): the canonical composition isomorphisms for compact-support
direct image satisfy associativity. -/

/- Remark 63.3.14 (2): the canonical composition isomorphisms for compact-support
direct image commute with base change in two vertically pasted cartesian squares. -/


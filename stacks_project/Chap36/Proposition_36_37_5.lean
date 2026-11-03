/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Localization
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Proposition 36.37.5: for a quasi-compact and quasi-separated scheme with the resolution
property, the canonical exact functor from bounded finite locally free homotopy objects to
perfect derived objects factors through an exact equivalence after localizing at
quasi-isomorphisms. -/


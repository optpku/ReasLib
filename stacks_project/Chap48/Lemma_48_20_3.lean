/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NormalizedDualizing.CoverIndependence

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Hom

universe u

/- Lemma 48.20.3: if a dualizing complex on a scheme of finite type over `S` is normalized
relative to `ωS` on one finite open cover by schemes separated over `S`, then there is a dualizing
complex normalized relative to `ωS` on any other such cover, with the same underlying complex. -/


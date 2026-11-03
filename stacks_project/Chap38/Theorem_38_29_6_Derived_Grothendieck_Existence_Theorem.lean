/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.FormalCompletion.Algebraization

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open RingedSite.Hom.DerivedAdjunction

noncomputable section

universe u

/- Theorem 38.29.6 (Derived Grothendieck Existence Theorem): in Situation
38.29.1, a compatible system of pseudo-coherent complexes on the infinitesimal
thickenings is induced by a pseudo-coherent complex on `X`, compatibly with the
transition maps. -/


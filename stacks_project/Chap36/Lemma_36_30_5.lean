/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Pushforward.FlatCoefficients

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.Hom
open RingedSite.Hom.DerivedAdjunction

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived

/- Lemma 36.30.5 (1): the derived pushforward of a pseudo-coherent complex along a flat,
proper morphism of finite presentation is pseudo-coherent. -/

/- Lemma 36.30.5 (2): for a pseudo-coherent complex and any cartesian base-change square,
the canonical derived base-change component for its pushforward is invertible. -/

end AlgebraicGeometry.Scheme.ModuleDerived

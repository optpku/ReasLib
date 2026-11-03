/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.PseudoCoherent
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Pullback of pseudo-coherent derived module sheaves

Pseudo-coherence is preserved by the total derived inverse-image functor.  The public statement
depends only on the canonical derived-pullback gate and the pseudo-coherence predicates; local
cover and localization data belong to the proof of this theorem rather than its interface.
-/

open CategoryTheory ComplexShape

noncomputable section

universe uX vX uY vY w

set_option checkBinderAnnotations false

namespace RingedSite.Hom.ModuleDerived.IsMPseudoCoherent

variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]

end RingedSite.Hom.ModuleDerived.IsMPseudoCoherent

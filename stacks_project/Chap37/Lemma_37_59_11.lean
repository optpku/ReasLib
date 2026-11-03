/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Relative.Module
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}}

/- Lemma 37.59.11 (1): every module over the source of a locally finite type morphism is
`m`-pseudo-coherent relative to the target for `m > 0`. -/

/- Lemma 37.59.11 (2): relative `0`-pseudo-coherence of a module is equivalent to finite
type. -/

/- Lemma 37.59.11 (3): relative `(-1)`-pseudo-coherence of a module is equivalent to
quasi-coherence together with relative finite presentation. -/

end AlgebraicGeometry.Scheme.Modules

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Module.Basic
public import ReasLib.RingTheory.CohenMacaulay.SerreCondition

/-!
# Stalkwise depth conditions for module sheaves

This leaf owns pointwise depth and Serre `(S_k)` predicates for modules on a
locally ringed space. Scheme-level finiteness bridges belong in the scheme
specialization layer.
-/

@[expose] public section

open AlgebraicGeometry
open scoped ENat

noncomputable section

universe u

namespace AlgebraicGeometry.LocallyRingedSpace.Modules

variable {X : LocallyRingedSpace.{u}}

namespace HasFiniteStalks

end HasFiniteStalks

end AlgebraicGeometry.LocallyRingedSpace.Modules

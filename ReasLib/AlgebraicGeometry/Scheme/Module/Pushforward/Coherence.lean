/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Coherence of scheme-module pushforward

The ambient `Scheme.Modules` pushforward comparisons form the reusable
composition and identity coherence layer.  Quasi-coherent restrictions build on
these equations without exposing the underlying ringed-site maps.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {W X Y Z : Scheme.{u}}

namespace pushforwardComp

end pushforwardComp

end AlgebraicGeometry.Scheme.Modules

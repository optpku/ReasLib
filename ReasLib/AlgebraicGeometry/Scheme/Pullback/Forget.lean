/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Forgetting scheme pullbacks
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

namespace Scheme.Pullback

variable {X Y S : Scheme.{u}}

end Scheme.Pullback

end AlgebraicGeometry

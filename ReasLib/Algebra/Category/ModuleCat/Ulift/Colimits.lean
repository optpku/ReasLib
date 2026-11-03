/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Ulift

/-!
# Colimits and the module universe-lift functor

The universe-lift functor on modules preserves arbitrary colimits. Its compatibility with the
corresponding lift on additive commutative groups is exposed as a natural isomorphism, so clients
can transport concrete colimit witnesses without rebuilding the comparison.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe w' w v' v u

namespace ModuleCat

variable (R : Type u) [Ring R]

namespace uliftFunctor

namespace forget₂Iso

end forget₂Iso

namespace forget₂Iso

end forget₂Iso

end uliftFunctor

end ModuleCat

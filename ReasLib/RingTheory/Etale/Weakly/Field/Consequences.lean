/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Etale.Weakly.Field
import Mathlib.Tactic.CrossRefAttribute

/-!
# Consequences of weak etaleness over a field

Weakly etale algebras over a field are integral and are built from finite separable extensions.
The property is inherited by subalgebras and quotients and is preserved by tensor products.

@stack 0CKR
-/

@[expose] public section

open scoped TensorProduct

universe u

namespace Algebra.WeaklyEtale

variable {K B : Type u} [Field K] [CommRing B] [Algebra K B]

end Algebra.WeaklyEtale

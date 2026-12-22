/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Etale.Weakly
public import ReasLib.RingTheory.RingHom.IndEtale.Basic
public import ReasLib.RingTheory.Etale.Weakly.TensorSquare
import Mathlib.Tactic.CrossRefAttribute

/-!
# Maximal weakly etale subalgebras over fields

For a field `K` and a commutative `K`-algebra `A`, this file owns the greatest weakly etale
`K`-subalgebra of `A`.  The concrete owner is the supremum in `Subalgebra K A`; its universal
property, canonical weakly etale instance, and elementwise API are exposed separately.

The field hypothesis is intentional.  Over a general base ring, images of weakly etale algebras
need not provide the closure property used to prove that this supremum is itself weakly etale.
@stack 0CKS
-/

@[expose] public section

universe u v

namespace Subalgebra

variable (K : Type u) [Field K]
variable (A : Type v) [CommRing A] [Algebra K A]

/-- The supremum of the weakly etale `K`-subalgebras of `A`. -/
@[stacks 0CKS "maximal weakly etale subalgebra"]
def maximalWeaklyEtale : Subalgebra K A :=
  sSup {B : Subalgebra K A | Algebra.WeaklyEtale K B}

namespace maximalWeaklyEtale

end maximalWeaklyEtale

end Subalgebra

namespace WeaklyEtale

@[inherit_doc Subalgebra.maximalWeaklyEtale]
scoped notation:max "B_max(" A "⁄" K ")" => Subalgebra.maximalWeaklyEtale K A

end WeaklyEtale

open scoped WeaklyEtale

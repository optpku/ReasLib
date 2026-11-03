/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.LinearMap.Frobenius
public import Mathlib.LinearAlgebra.TensorProduct.Map

@[expose] public section

universe u u' v

open TensorProduct

namespace LinearMap.Frobenius

section

variable {k : Type u} {V : Type v} {p : ℕ}
variable [Field k] [Fact p.Prime] [CharP k p] [AddCommGroup V] [Module k V]
variable (k' : Type u') [Field k'] [Algebra k k'] [CharP k' p]

end

variable {k : Type u} {V : Type v} {p : ℕ}
variable [Field k] [IsAlgClosed k] [Fact p.Prime] [CharP k p]
variable [AddCommGroup V] [Module k V] [FiniteDimensional k V]

end LinearMap.Frobenius

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Finiteness.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.Adic.Homology
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Trace
public import ReasLib.Algebra.Ring.CommutatorQuotient.Equiv

/-!
# Traces and cohomology of Cartesian perfect prime-adic towers
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits
open scoped Ring

namespace CategoryTheory.DerivedCategory.IsPerfect

section StageTrace

variable {ℓ : ℕ}
variable (K : (n : ℕ) → DerivedCategory (ModuleCat.{u} (ZMod (ℓ ^ (n + 1)))))
variable (hK : ∀ n, (K n).IsPerfect)
variable (π : ∀ n, End (K n))

end StageTrace

variable {ℓ : ℕ} [Fact ℓ.Prime]
variable (K : (n : ℕ) → DerivedCategory (ModuleCat.{u} (ZMod (ℓ ^ (n + 1)))))
variable (hK : ∀ n, (K n).IsPerfect)
variable (π : ∀ n, End (K n))

end CategoryTheory.DerivedCategory.IsPerfect

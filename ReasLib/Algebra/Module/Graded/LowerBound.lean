/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Group.Action.NatInt.LowerBound
public import ReasLib.Algebra.Module.Graded.Reindex

/-!
# Graded modules on integer degrees bounded below

The canonical graded-module structure on lower-bounded integer pieces is obtained by reindexing
along the equivariant inclusion into `ℤ`.
-/

@[expose] public section

universe u v

namespace DirectSum.Gmodule.LowerBound

/-- The homogeneous module pieces whose integer degrees are bounded below by `k`. -/
abbrev pieces (k : ℤ) (M : ℤ → Type v) : {d : ℤ // k ≤ d} → Type v :=
  fun d ↦ M d.1

section AddMonoid

variable (A : ℕ → Type u) (M : ℤ → Type v)
variable [∀ n, AddMonoid (A n)] [∀ d, AddMonoid (M d)]
variable [GradedMonoid.GMonoid A] [DirectSum.Gmodule A M]

end AddMonoid

end DirectSum.Gmodule.LowerBound

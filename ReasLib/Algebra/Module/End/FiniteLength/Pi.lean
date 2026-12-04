/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.End.FiniteLength

/-!
# Invariants of finite-length module endomorphisms

This module re-exports the determinant, trace, and characteristic polynomial of endomorphisms
of finite-length modules over local rings. These invariants are computed from the induced maps
on the residue-field base changes of the factors of an endomorphism-stable composition series.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

universe u v w

namespace Module.End

end Module.End

end

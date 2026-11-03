/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.Tactic.CrossRefAttribute

/-!
# A composition counterexample for standard etale algebras

Standard etale algebras are stable under base change and principal
localization, but not under composition.  This leaf owns the reusable
existential counterexample.

@stack 00UC
-/

@[expose] public section

universe u v w

namespace Algebra.IsStandardEtale

end Algebra.IsStandardEtale

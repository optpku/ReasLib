/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import ReasLib.Algebra.Homology.CochainComplex.FiniteProjective.KProjective
public import ReasLib.Algebra.Homology.CochainComplex.FiniteProjective.Trace
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect

/-!
# Traces of perfect derived objects

The trace in the additive commutator quotient is computed from any bounded
finite-projective representative and any representing chain map.
-/

public section

noncomputable section

universe u

open CategoryTheory
open scoped Ring

namespace DerivedCategory.IsPerfect

variable {R : Type u} [Ring R]

end DerivedCategory.IsPerfect

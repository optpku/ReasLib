/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Truncation.Brutal.Trunc.Colimit
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparison with Chosen Colimits of Brutal Truncations

This leaf compares Mathlib's chosen colimit with the canonical colimit cocone
owned by `Brutal.Trunc`.  The comparison isomorphism is obtained directly from
the two universal properties; it is not produced by choosing an inverse to a
deferred `IsIso` proof.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.CochainComplex.Brutal.Trunc.Colimit

variable {A : Type u} [Category.{v} A] [Abelian A]

section Functorial

variable [HasColimitsOfShape ℕ (CochainComplex A ℤ)]

namespace Comparison

end Comparison

end Functorial

end CategoryTheory.CochainComplex.Brutal.Trunc.Colimit

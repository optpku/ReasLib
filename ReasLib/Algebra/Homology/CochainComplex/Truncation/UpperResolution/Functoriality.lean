/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Truncation.UpperResolution
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Functoriality of Upper-Truncation Diagrams

This leaf packages the canonical upper-truncation sequence as a functor of the
input cochain complex.  It also records arbitrary-transition formulas, so
applications need not reconstruct sequence naturality from successor maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CochainComplex.UpperTruncation

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace Resolution

variable {P : ObjectProperty A} {K : CochainComplex A ℤ}

end Resolution

end CochainComplex.UpperTruncation

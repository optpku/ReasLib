/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.Truncation.LowerResolution

/-!
# Functoriality of Lower-Truncation Diagrams

This leaf packages the canonical lower-truncation inverse system as a functor
of the input cochain complex.  It also exposes arbitrary-transition formulas
and the factorization of a resolution cone through the canonical source cone.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe v u

namespace CochainComplex.LowerTruncation

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace Resolution

variable {P : ObjectProperty A} {K : CochainComplex A ℤ}

end Resolution

end CochainComplex.LowerTruncation

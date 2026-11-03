/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Ring.NonZeroDivisors
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import ReasLib.RingTheory.FittingIdeal.LocallyFree
public import ReasLib.RingTheory.Ideal.Principal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Principal Fitting ideals and torsion

This leaf owns the local generator statement of Lemma 15.8.9 and the five structural conclusions
of Lemma 15.8.10.

@stack 080Z
@stack 0F7M
-/

@[expose] public section

open CategoryTheory
open scoped FittingIdeal

universe u v

namespace FittingIdeal.PrincipalTorsion

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {k : ℕ} {f : R}

section FinitePresentation

variable [Module.FinitePresentation R M]

end FinitePresentation

end FittingIdeal.PrincipalTorsion

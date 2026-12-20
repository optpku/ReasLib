/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Divisibility.Units
public import Mathlib.Algebra.Regular.SMul
public import Mathlib.Basic.Finite.Defs
public import ReasLib.RingTheory.CohenMacaulay.Module
public import ReasLib.RingTheory.Ideal.AssociatedGraded.Presentation
public import ReasLib.RingTheory.LocalRing.HilbertFunction

/-!
# One-dimensional Cohen–Macaulay local rings of embedding dimension two

A cotangent linear form relatively prime to an eventual homogeneous relation
lifts to a regular element, controls maximal-ideal powers, and determines the
relation ideal and Hilbert function.
-/

@[expose] public section

universe u

open IsLocalRing MvPolynomial
open Ideal.AssociatedGraded

namespace MvPolynomial

/-- The two-variable linear form with coefficients `α` and `β` is `C α * X 0 + C β * X 1`. -/
noncomputable def linearForm {k : Type u} [CommRing k] (α β : k) : MvPolynomial (Fin 2) k :=
  C α * X 0 + C β * X 1

end MvPolynomial

namespace IsLocalRing

variable {A : Type u} [CommRing A] [IsLocalRing A]

/-- The cotangent class of `z` is the linear combination with coefficients `α` and `β`
of the cotangent classes of the two elements in `x`. -/
def IsLinearFormClass (x : Fin 2 → maximalIdeal A) (α β : ResidueField A)
    (z : maximalIdeal A) : Prop :=
  (maximalIdeal A).toCotangent z =
    α • (maximalIdeal A).toCotangent (x 0) + β • (maximalIdeal A).toCotangent (x 1)

end IsLocalRing

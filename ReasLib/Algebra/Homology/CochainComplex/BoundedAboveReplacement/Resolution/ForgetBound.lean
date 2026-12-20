/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded.Fixed.Termwise.Minus
public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution
public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.Variable
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Forgetting the Cutoff of a Bounded-Above Resolution

A fixed-upper-bound resolution canonically determines a variable-bound resolution. The
construction is functorial and retains the underlying complex and comparison map.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CochainComplex.StrictlyLE.TermsIn.QuasiIsoFrom

variable {A : Type u} [Category.{v} A] [HasZeroMorphisms A] [CategoryWithHomology A]
  {P : ObjectProperty A} {a : ℤ} {K : CochainComplex A ℤ}

/-- Forget the specified upper cutoff of a fixed-bound left resolution. -/
@[stacks 05T7 "forgetting the cutoff of a bounded-above resolution"]
def forgetBound (R : StrictlyLE.TermsIn.QuasiIsoFrom P a K) :
    Minus.TermsIn.QuasiIsoFrom P K :=
  Minus.TermsIn.QuasiIsoFrom.mk
    ((StrictlyLE.TermsIn.forgetBound P a).obj R.model) R.comparison R.hw

end CochainComplex.StrictlyLE.TermsIn.QuasiIsoFrom

namespace CochainComplex.Minus.TermsIn.QuasiIsoFrom

variable {A : Type u} [Category.{v} A] [HasZeroMorphisms A] [CategoryWithHomology A]
  {P : ObjectProperty A} {K : CochainComplex A ℤ}

end CochainComplex.Minus.TermsIn.QuasiIsoFrom


/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded.Fixed.Termwise.Plus
public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution
public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.Variable
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Forgetting the Cutoff of a Bounded-Below Resolution

A fixed-lower-bound resolution canonically determines a variable-bound resolution. The
construction is functorial and retains the underlying complex and comparison map.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CochainComplex.StrictlyGE.TermsIn.QuasiIsoTo

variable {A : Type u} [Category.{v} A] [HasZeroMorphisms A] [CategoryWithHomology A]
  {P : ObjectProperty A} {a : ℤ} {K : CochainComplex A ℤ}

/-- Forget the specified lower cutoff of a fixed-bound right resolution. -/
@[stacks 05T6 "forgetting the cutoff of a bounded-below resolution"]
def forgetBound (R : StrictlyGE.TermsIn.QuasiIsoTo P a K) :
    Plus.TermsIn.QuasiIsoTo P K :=
  Plus.TermsIn.QuasiIsoTo.mk
    ((StrictlyGE.TermsIn.forgetBound P a).obj R.model) R.comparison R.hw

end CochainComplex.StrictlyGE.TermsIn.QuasiIsoTo

namespace CochainComplex.Plus.TermsIn.QuasiIsoTo

variable {A : Type u} [Category.{v} A] [HasZeroMorphisms A] [CategoryWithHomology A]
  {P : ObjectProperty A} {K : CochainComplex A ℤ}

/-- Refine a variable-bound right resolution by an explicitly supplied lower cutoff. -/
@[stacks 05T6 "refining a bounded-below resolution by a specified cutoff"]
def withBound (R : Plus.TermsIn.QuasiIsoTo P K) (a : ℤ)
    (h : R.complex.IsStrictlyGE a) : StrictlyGE.TermsIn.QuasiIsoTo P a K :=
  StrictlyGE.TermsIn.QuasiIsoTo.mk
    ⟨R.complex, ⟨h, R.term_mem⟩⟩ R.comparison R.hw

end CochainComplex.Plus.TermsIn.QuasiIsoTo


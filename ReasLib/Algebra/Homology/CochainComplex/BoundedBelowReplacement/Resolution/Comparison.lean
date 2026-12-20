/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Predicate
public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.Mono
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Source Comparison for Bounded-Below Resolutions

This file bridges the elementary source-facing replacement predicates to the canonical fixed
lower-bound right-resolution objects.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CochainComplex.StrictlyGE.TermsIn.QuasiIsoTo

variable {A : Type u} [Category.{v} A] [HasZeroMorphisms A] [CategoryWithHomology A]
variable {P : ObjectProperty A} {a : ℤ} {K : CochainComplex A ℤ}

/-- Expose a canonical fixed-lower-bound right resolution as the source-facing bounded
quasi-isomorphism predicate. -/
@[stacks 05T6 "canonical lower resolution as source predicate"]
abbrev toBoundedQuasiIso (R : QuasiIsoTo P a K) :
    CochainComplex.Plus.TermsIn.Bounded.QuasiIso
      P a K R.complex R.comparison where
  toBounded :=
    { strictlyGE := R.model.property.1
      term_mem := R.model.property.2 }
  quasiIso := R.hw

namespace Mono

end Mono

end CochainComplex.StrictlyGE.TermsIn.QuasiIsoTo

namespace CochainComplex.Plus.TermsIn

variable {A : Type u} [Category.{v} A] [HasZeroMorphisms A] [CategoryWithHomology A]
variable {P : ObjectProperty A} {a : ℤ} {K I : CochainComplex A ℤ} {α : K ⟶ I}

namespace Bounded.QuasiIso

/-- Regard source-facing bounded replacement data as the canonical fixed-bound right
resolution. -/
@[stacks 05T6 "source predicate as canonical lower resolution"]
def toResolution (h : Bounded.QuasiIso P a K I α) :
    CochainComplex.StrictlyGE.TermsIn.QuasiIsoTo P a K :=
  CochainComplex.StrictlyGE.TermsIn.QuasiIsoTo.mk h.toStrictlyGE α h.quasiIso

end Bounded.QuasiIso

namespace Bounded.QuasiIso.Mono

/-- Regard source-facing termwise-monomorphic data as the canonical monomorphic fixed-bound
right resolution. -/
@[stacks 05T6 "source predicate as canonical monomorphic lower resolution"]
def toResolution (h : Bounded.QuasiIso.Mono P a K I α) :
    CochainComplex.StrictlyGE.TermsIn.QuasiIsoTo.Mono P a K :=
  CochainComplex.StrictlyGE.TermsIn.QuasiIsoTo.Mono.mk
    h.toStrictlyGE α h.quasiIso
      (HomologicalComplex.mono_of_mono_f α h.term_mono)

end Bounded.QuasiIso.Mono

namespace Resolution

end Resolution

end CochainComplex.Plus.TermsIn

namespace CochainComplex.StrictlyGE.TermsIn.QuasiIsoTo

variable {A : Type u} [Category.{v} A] [HasZeroMorphisms A] [CategoryWithHomology A]
variable {P : ObjectProperty A} {a : ℤ} {K : CochainComplex A ℤ}

namespace Mono

end Mono

end CochainComplex.StrictlyGE.TermsIn.QuasiIsoTo


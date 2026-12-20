/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Predicate
public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.Epi
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Source Comparison for Bounded-Above Resolutions

This file bridges the elementary source-facing replacement predicates to the canonical fixed
upper-bound left-resolution objects.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CochainComplex.StrictlyLE.TermsIn.QuasiIsoFrom

variable {A : Type u} [Category.{v} A] [HasZeroMorphisms A] [CategoryWithHomology A]
variable {P : ObjectProperty A} {a : ℤ} {K : CochainComplex A ℤ}

/-- Expose a canonical fixed-upper-bound left resolution as the source-facing bounded
quasi-isomorphism predicate. -/
@[stacks 05T7 "canonical upper resolution as source predicate"]
abbrev toBoundedQuasiIso (R : QuasiIsoFrom P a K) :
    CochainComplex.Minus.TermsIn.Bounded.QuasiIso
      P a K R.complex R.comparison where
  toBounded :=
    { strictlyLE := R.model.property.1
      term_mem := R.model.property.2 }
  quasiIso := R.hw

namespace Epi

end Epi

end CochainComplex.StrictlyLE.TermsIn.QuasiIsoFrom

namespace CochainComplex.Minus.TermsIn

variable {A : Type u} [Category.{v} A] [HasZeroMorphisms A] [CategoryWithHomology A]
variable {P : ObjectProperty A} {a : ℤ} {K Q : CochainComplex A ℤ} {α : Q ⟶ K}

namespace Bounded.QuasiIso

/-- Regard source-facing bounded replacement data as the canonical fixed-bound left
resolution. -/
@[stacks 05T7 "source predicate as canonical upper resolution"]
def toResolution (h : Bounded.QuasiIso P a K Q α) :
    CochainComplex.StrictlyLE.TermsIn.QuasiIsoFrom P a K :=
  CochainComplex.StrictlyLE.TermsIn.QuasiIsoFrom.mk h.toStrictlyLE α h.quasiIso

end Bounded.QuasiIso

namespace Bounded.QuasiIso.Epi

/-- Regard source-facing termwise-epimorphic data as the canonical epimorphic fixed-bound left
resolution. -/
@[stacks 05T7 "source predicate as canonical epimorphic upper resolution"]
def toResolution (h : Bounded.QuasiIso.Epi P a K Q α) :
    CochainComplex.StrictlyLE.TermsIn.QuasiIsoFrom.Epi P a K :=
  CochainComplex.StrictlyLE.TermsIn.QuasiIsoFrom.Epi.mk
    h.toStrictlyLE α h.quasiIso
      (HomologicalComplex.epi_of_epi_f α h.term_epi)

end Bounded.QuasiIso.Epi

namespace Resolution

end Resolution

end CochainComplex.Minus.TermsIn

namespace CochainComplex.StrictlyLE.TermsIn.QuasiIsoFrom

variable {A : Type u} [Category.{v} A] [HasZeroMorphisms A] [CategoryWithHomology A]
variable {P : ObjectProperty A} {a : ℤ} {K : CochainComplex A ℤ}

namespace Epi

end Epi

end CochainComplex.StrictlyLE.TermsIn.QuasiIsoFrom


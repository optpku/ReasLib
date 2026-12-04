/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Module.FinitePresentation
public import ReasLib.Algebra.Category.ModuleCat.PureInjective.Resolution
public import ReasLib.Algebra.Category.ModuleCat.PureProjective.Resolution.HomComplex
public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Module

/-!
# Integer-indexed pure injective coresolutions

For use with the Hom complex in pure Ext, a pure injective coresolution is viewed as an
integer-indexed cochain complex. Its terms and differentials in nonnegative degrees come
from the original coresolution, and its terms in negative degrees are zero.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace ModuleCat.PureInjectiveCoresolution

variable {A : Type u} [CommRing A]
variable {N : ModuleCat.{v} A}

/-- The integer-indexed cochain complex obtained by extending a coresolution by zero in
negative degrees. -/
noncomputable def cochainComplex (I : PureInjectiveCoresolution N) :
    CochainComplex (ModuleCat.{v} A) ℤ :=
  I.cocomplex.extend ComplexShape.embeddingUpNat

end ModuleCat.PureInjectiveCoresolution

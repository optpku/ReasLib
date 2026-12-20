/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.FunctorialApproximation
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.Resolution

@[expose] public section

/-!
# Functorial K-Injective Resolutions

This module refines the neutral `FunctorialComplexApproximation` owner by recording the two
properties needed to compute unbounded right-derived functors: injectivity in every degree and
K-injectivity of every target complex. The construction of such a refinement is kept separate
from its reusable data and projection API.
-/

open CategoryTheory

universe w v u

namespace CochainComplex

variable (C : Type u) [Category.{v} C] [Abelian C]

namespace KInjectiveResolution

/-- A functorial K-injective resolution is a functorial complex approximation whose target has
injective terms and is K-injective for every input complex. -/
@[stacks 079P "functorial K-injective resolution"]
structure Functorial extends
    toApproximation : FunctorialComplexApproximation C where
  /-- Every term of every resolving complex is injective. -/
  injective (M : CochainComplex C ℤ) (n : ℤ) : Injective ((toFunctor.obj M).X n)
  /-- Every resolving complex is K-injective. -/
  isKInjective (M : CochainComplex C ℤ) : (toFunctor.obj M).IsKInjective

namespace Functorial

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Construct a functorial K-injective resolution from explicit approximation data and proofs. -/
def ofApproximation (J : FunctorialComplexApproximation C)
    (h_injective : ∀ (M : CochainComplex C ℤ) (n : ℤ),
      Injective ((J.toFunctor.obj M).X n))
    (h_isKInjective : ∀ (M : CochainComplex C ℤ),
      (J.toFunctor.obj M).IsKInjective) : Functorial C :=
  { toApproximation := J
    injective := h_injective
    isKInjective := h_isKInjective }

/-- The objectwise K-injective resolution supplied by a functorial resolution. -/
@[stacks 079P "objectwise K-injective resolution"]
def resolution (R : Functorial C) (M : CochainComplex C ℤ) :
    KInjectiveResolution M :=
  KInjectiveResolution.mk (R.toFunctor.obj M) (R.isKInjective M)
    (R.ι.app M) (R.quasiIso_app M)

end Functorial
end KInjectiveResolution

end CochainComplex

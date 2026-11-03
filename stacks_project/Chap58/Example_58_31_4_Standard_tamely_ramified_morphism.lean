/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.UniformizerRoot
public import ReasLib.RingTheory.DiscreteValuationRing.Localization.ReducedQuotient
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.UniformizerRoot.Tame

open AlgebraicGeometry Ideal IsLocalRing

universe u

noncomputable section

variable {A : Type u} [CommRing A] [IsNoetherianRing A]
variable (f : A) (hf : f ∈ nonZeroDivisors A)
variable [IsReduced (A ⧸ Ideal.span {f})]
variable (e : ℕ) (he : 1 ≤ e) (he_unit : IsUnit (e : A))
variable (p : Ideal A) [p.IsPrime] (hp : p ∈ (Ideal.span {f}).minimalPrimes)

/- Example 58.31.4 (Standard tamely ramified morphism) (1): at every minimal prime
over `(f)`, the localization of `A` is a discrete valuation ring in which the image of `f`
generates the maximal ideal. -/

/- Example 58.31.4 (Standard tamely ramified morphism) (2): the spectrum map of the
explicit root algebra `A[x]/(x ^ e - f)` is finite locally free. -/

/- Example 58.31.4 (Standard tamely ramified morphism) (3): after inverting `f`, the
spectrum map of the explicit root algebra is finite etale. -/

/- Example 58.31.4 (Standard tamely ramified morphism) (4): at every minimal prime
over `(f)`, the corresponding explicit root extension of the fraction field is tamely
ramified.  This is the affine codimension-one form of the source's final assertion. -/


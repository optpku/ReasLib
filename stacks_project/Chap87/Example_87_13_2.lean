/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Valuation.RankOneAdic
public import ReasLib.RingTheory.Valuation.PadicComplexInt
public import ReasLib.RingTheory.Valuation.RationalExponentSeries
public import ReasLib.AlgebraicGeometry.FormalSpectrum.ValuationExample
public import stacks_project.Chap87.Example_87_13_2_FormalSpectrum
public import stacks_project.Chap87.Example_87_13_2_RationalExponentSeries
import StacksCheckRecall

/-!
# Example 87.13.2

A complete valuation ring of rank at most one has a maximal weak ideal of
definition which need not be an ideal of definition. Its fppf sheaf formal
spectrum is affine, and its residue-field morphism is a thickening.

The rank-at-most-one hypothesis is an authorized erratum to the original
unrestricted valuation-ring assertion, which fails in higher rank.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology IsLocalRing
open AlgebraicGeometry AlgebraicGeometry.AffineFormalAlgebraicSpace
open AlgebraicGeometry.ChosenBigFppfSite ValuationRing.Adic RationalExponentSeries

export ValuationRing.Adic (valuationRingComap)

universe u

/- Example 87.13.2: The maximal weak ideal and the affine sheaf formal spectrum with its residue thickening. -/


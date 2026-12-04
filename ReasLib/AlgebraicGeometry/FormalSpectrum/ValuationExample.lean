/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Valuation.RankOneAdic
public import ReasLib.AlgebraicGeometry.FormalSpectrum.ChosenFppf

/-!
# Valuation rings and formal spectra on the chosen fppf site

This module re-exports the restriction of a valuation ring's fraction-field
valuation to the ring. It also re-exports the chosen fppf formal-spectrum module,
which describes the sheaf colimit of the weak-ideal quotient diagram and its
canonical maps from the quotient stages.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open IsLocalRing ValuationRing.Adic AlgebraicGeometry.ChosenBigFppfSite

namespace AlgebraicGeometry.AffineFormalAlgebraicSpace

end AlgebraicGeometry.AffineFormalAlgebraicSpace

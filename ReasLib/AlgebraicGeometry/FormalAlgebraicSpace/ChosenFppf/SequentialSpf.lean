/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.Order.Filter.CountablyGenerated
public import ReasLib.RingTheory.Topology.SequentialQuotients
public import ReasLib.RingTheory.Ideal.LocallyNilpotent
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.TypeConditions
public import ReasLib.AlgebraicGeometry.FormalSpectrum.ChosenFppf

/-!
# Sequential formal spectra

Countable neighbourhood bases and sequential quotient limits characterize countably indexed
formal spectra on the full big fppf site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry.ChosenBigFppfSite
open AlgebraicGeometry.AffineFormalAlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.IsAffineFormalAlgebraicSpace

variable {S : Scheme.{u}}

end AlgebraicGeometry.IsAffineFormalAlgebraicSpace

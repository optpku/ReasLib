/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IsoOverOpen.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePresentation.IsoOverOpen
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.HenselianLocalRing.Spectrum

/-!
# Base change to the punctured henselization of a decent algebraic space

Slice base change along `fromHenselization` lifts to finite-presentation
iso-over-open slice categories, from the complement of a closed point to the
punctured spectrum of the henselization.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace

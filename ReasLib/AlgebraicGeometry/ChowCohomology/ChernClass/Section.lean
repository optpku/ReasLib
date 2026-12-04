/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.RankDecomposition
public import ReasLib.AlgebraicGeometry.ChowGroup.Relative.Cycle
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.RegularSequence
public import ReasLib.AlgebraicGeometry.Scheme.Module.ZeroScheme.FiniteLocallyFree

/-!
# Chow Chern classes and zero schemes of sections

This module brings together Chern classes organized by the rank loci of a finite
locally free module and the relative Chow cycle construction. It also re-exports
regular-sequence conditions for ideal sheaves and the zero scheme of a section
of a finite locally free module of constant rank.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.ChernClass

end AlgebraicGeometry.ChernClass

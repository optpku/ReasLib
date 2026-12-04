/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FittingIdeal.Locus
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FinitePresentation


/-!
# Imports for finite presentation of Fitting locus immersions

This module re-exports the Fitting locus imports for algebraic spaces, which
cover Fitting ideals and the closed, open, and locally closed subspaces used
to describe rank loci. It also re-exports finite presentation of morphisms
of algebraic spaces, the conjunction of local finite presentation,
quasi-compactness, and quasi-separatedness.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace

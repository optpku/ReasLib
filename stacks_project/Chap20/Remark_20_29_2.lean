/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.FiniteReplacement
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.Filtered.Finite
import StacksCheckRecall

@[expose] public section

/- [stacks 0BKL] Remark 20.29.2: for a bounded-below complex with finite filtrations, one may
construct the hypercohomology spectral sequence directly by choosing a strict filtered-injective
replacement and applying the left-exact filtered spectral-sequence construction. -/

namespace AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.SpectralSequence.Finite

#check @gradedPieceComplex
#check @underlyingComplex
#check @gradedPieceComplexMap
#check @underlyingComplexMap

end AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections.SpectralSequence.Finite

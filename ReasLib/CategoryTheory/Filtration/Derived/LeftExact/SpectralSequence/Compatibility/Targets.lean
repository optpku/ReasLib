/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.PointwiseValue
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Below.Basic
public import ReasLib.CategoryTheory.Filtration.Derived.BoundedFunctor
public import ReasLib.CategoryTheory.Filtration.Derived.LeftExact.SpectralSequence.Targets.Complex
public import ReasLib.CategoryTheory.Filtration.LeftExact
public import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives

/-!
# Short Names for Finite Filtered Right-Derived Targets

This export-only leaf exposes the complex, pointwise value, page-one, and abutment targets under
the neutral `FilteredComplex.RightDerived.Finite` namespace.
-/

@[expose] public section

namespace CategoryTheory.FilteredComplex.RightDerived.Finite

export CategoryTheory.FilteredObject.Finite.RightDerived.SpectralSequence
  (gradedPieceComplex underlyingComplex gradedPieceComplexMap underlyingComplexMap
    gradedPieceSource underlyingSource gradedPieceSourceMap underlyingSourceMap 
         
    )

namespace GradedPiece

export CategoryTheory.FilteredObject.Finite.Plus.GradedPiece (cochain homotopy)

end GradedPiece

namespace Underlying

export CategoryTheory.FilteredObject.Finite.Plus.Forget (cochain homotopy)

end Underlying

namespace PageOne

end PageOne

namespace Abutment

end Abutment

end CategoryTheory.FilteredComplex.RightDerived.Finite

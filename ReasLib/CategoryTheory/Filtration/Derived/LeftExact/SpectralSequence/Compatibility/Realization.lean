/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.LeftExact.Displayed
public import ReasLib.CategoryTheory.Filtration.Derived.LeftExact.SpectralSequence.Existence
public import ReasLib.CategoryTheory.Filtration.Derived.LeftExact.SpectralSequence.Realization
public import ReasLib.CategoryTheory.Filtration.Derived.LeftExact.SpectralSequence.Realization.Resolution
public import ReasLib.CategoryTheory.Filtration.Derived.LeftExact.SpectralSequence.Total.Abutment
public import ReasLib.CategoryTheory.Filtration.Derived.LeftExact.SpectralSequence.Total.PageOne

/-!
# Short Names for Finite Filtered Right-Derived Realizations

This export-only leaf exposes realization objects, displayed and total functors, page-one and
abutment comparisons, and existence interfaces under the neutral
`FilteredComplex.RightDerived.Finite.Realization` namespace.  Map computations live in the
separate `Compatibility.Map` leaf.
-/

@[expose] public section

namespace CategoryTheory.FilteredComplex.RightDerived.Finite

namespace Realization

namespace Total

end Total

end Realization

end CategoryTheory.FilteredComplex.RightDerived.Finite

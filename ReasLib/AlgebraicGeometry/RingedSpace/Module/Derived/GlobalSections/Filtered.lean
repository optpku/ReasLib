/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections
public import ReasLib.CategoryTheory.Filtration.Derived.RightDerived.SpectralSequence

/-!
# Filtered derived global sections

This file specializes the generic unbounded filtered right-derived spectral-sequence API to
global sections of modules on a ringed space.  The resolution, comparison, and association data
remain owned by the generic construction; this namespace supplies the domain-facing names used by
hypercohomology arguments.
-/

@[expose] public section

open CategoryTheory CategoryTheory.FilteredComplex

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections

namespace Filtered

end Filtered

namespace StageCohomology

end StageCohomology

namespace SpectralSequence

namespace Realization

end Realization

end SpectralSequence

end AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections

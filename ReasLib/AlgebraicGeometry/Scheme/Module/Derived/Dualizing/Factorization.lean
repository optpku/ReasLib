/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.Pseudofunctor
public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.CohenMacaulay
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NormalizedDualizing.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.CohenMacaulay
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.NewUpperShriek

/-!
# Factorization and relative dualizing complexes

This module collects interfaces for exceptional inverse image via compactification
and for normalizing dualizing complexes along finite-type morphisms. Relative
dimension and the Cohen–Macaulay case provide the setting for comparing the
normalizations associated with a factorization.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace.ModuleDerived
open scoped DerivedCategory.CohomologyIn MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace UpperShriekAssignment

end UpperShriekAssignment

namespace Hom
namespace NormalizedDualizingComplex
namespace RelativeTo

end RelativeTo
end NormalizedDualizingComplex

namespace NewUpperShriek

end NewUpperShriek
end Hom
end Scheme
end AlgebraicGeometry

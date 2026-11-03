/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.Curve

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.RingedSpace.ModuleDerived
open DerivedCategory.ShiftedHom.Boundary
open scoped DerivedExt

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace DerivedQCoh
namespace ProperDualizingComplex

/- The degree-`-1` cohomology sheaf of the proper dualizing complex of a scheme over a
field. -/

/- The curve dualizing module is the degree-`-1` cohomology sheaf of the proper
dualizing complex. -/

/- The canonical boundary map from degree-`-1` derived `Ext` to morphisms into the
curve dualizing module. -/

/- Evaluation of `curveModuleBoundary` is the canonical cohomological boundary map
after forgetting to ambient derived modules. -/

/- In dimension at most one, the boundary map from degree-`-1` derived `Ext` to
morphisms into the curve dualizing module is bijective. -/

/- The direct comparison from morphisms into the curve dualizing module to the
ground-field dual of first proper cohomology. -/

/- In dimension at most one, the curve-module comparison on an element produced by
`curveModuleBoundary` is the derived `Ext` comparison in degree `-1`. -/

end ProperDualizingComplex
end DerivedQCoh
end Scheme
end AlgebraicGeometry

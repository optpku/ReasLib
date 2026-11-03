/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.PointClosure
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Impurity.Descent
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Relative.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

@[expose] public section

open CategoryTheory Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace Modules
namespace Impurity

end Impurity
end Modules
end Scheme
end AlgebraicGeometry

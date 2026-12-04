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

/-!
# Impurity in inverse systems of schemes

This module collects the import contexts for impurity descent and base change
of relative associated points, together with quasi-coherent sheaves and finite
type morphisms. Its limit imports supply the reduced closures and residue
fields of the stagewise images of a point in an inverse limit of schemes with
affine transition maps.
-/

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

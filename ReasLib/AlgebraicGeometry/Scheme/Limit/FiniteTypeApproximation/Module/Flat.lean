/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.FiniteTypeApproximation.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatOver

/-!
# Relative flatness in module approximation

This module brings together the finite-type approximation setting for coherent
scheme modules and the relative flatness API for module sheaves on ringed
spaces. The latter uses the module obtained by restricting scalars along the
inverse-image map of structure sheaves.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.FiniteTypeApproximationDiagram

end AlgebraicGeometry.FiniteTypeApproximationDiagram

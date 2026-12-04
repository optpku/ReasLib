/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.FunctionFieldDegree
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.GenericPoints.FiniteNeighborhood

/-!
# Function fields and finite neighborhoods of generic points

This module brings together function-field degrees and finite neighborhoods of generic
points for the study of quasi-finite morphisms. For a morphism of integral schemes with a
supplied finite extension of function fields, the degree is the dimension of the source
function field over the target function field.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

namespace FiniteFunctionFieldExtension

end FiniteFunctionFieldExtension

end AlgebraicGeometry.Scheme.Hom

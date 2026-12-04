/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.Scheme.FunctionField.Normalization
public import ReasLib.AlgebraicGeometry.Scheme.FunctionField.Inertia
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDegree.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.Henselization
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.GeometricallyUnibranch

/-!
# Unramified extensions of function fields

This module re-exports normalization in function-field extensions and the
construction that lifts function-field automorphisms to the normalization.
It also brings together the APIs for étale fibre degrees, henselization and
normalization, and geometrically unibranch schemes in the study of étale and
unramified morphisms.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.FunctionFieldExtension

end AlgebraicGeometry.Scheme.FunctionFieldExtension

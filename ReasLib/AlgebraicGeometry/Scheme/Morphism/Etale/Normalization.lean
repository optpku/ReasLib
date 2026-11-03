/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.Integral
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FunctionField.Normalization
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Normalization
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.WeaklyEtale.Normal

/-!
# Normalization of connected finite étale covers

This module records integrality, generic-point behavior, and normalization comparison for a
connected finite étale morphism over a normal integral scheme.
-/

@[expose] public section

open AlgebraicGeometry
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.WeaklyEtale
open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom

end

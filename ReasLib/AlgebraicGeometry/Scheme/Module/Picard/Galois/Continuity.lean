/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Limit.Invertible
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Galois
public import ReasLib.AlgebraicGeometry.Scheme.OverField

/-!
# Continuity of Galois actions on Picard groups

The canonical Galois action on the Picard group after base change is continuous when the
Picard group has the discrete topology.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped MonoidalCategory

universe u

namespace AlgebraicGeometry.FieldExtension

end AlgebraicGeometry.FieldExtension

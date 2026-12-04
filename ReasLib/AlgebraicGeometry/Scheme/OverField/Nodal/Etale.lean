/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.Nodal.BaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Étale morphisms and nodal curves

This module re-exports field base change material for nodal curves together
with Mathlib's étale morphism API. The imports provide the setting for
comparing nodal singularities in étale neighborhoods.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

end AlgebraicGeometry.SchemeOverField

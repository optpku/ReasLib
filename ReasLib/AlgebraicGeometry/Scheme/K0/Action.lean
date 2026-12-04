/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.K0.Module
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal

/-!
# Tensor products and coherent K-theory

This module gathers the perfect-complex and coherent Grothendieck group
infrastructure for the tensor action in K-theory. It also re-exports
cohomology sheaves of derived modules and the tensor product and internal Hom
for sheaves of modules on schemes.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.K0'.Action

variable (X : Scheme.{u}) [IsLocallyNoetherian X]

end AlgebraicGeometry.Scheme.K0'.Action

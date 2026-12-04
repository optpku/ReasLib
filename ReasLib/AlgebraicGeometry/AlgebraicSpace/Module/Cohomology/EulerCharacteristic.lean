/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Coherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Cohomology.Field
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeRealization
public import Mathlib.Algebra.Homology.EulerCharacteristic

/-!
# Euler characteristic imports for algebraic spaces

This module collects the interfaces for coherent sheaves on the small étale site,
sheaf cohomology over a field, and proper morphisms of algebraic spaces. It also
re-exports the realization of schemes as algebraic spaces and Mathlib's Euler
characteristic for homological complexes.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.SmallEtale.Modules

variable {k : Type u} [Field k]

end AlgebraicGeometry.AlgebraicSpace.SmallEtale.Modules

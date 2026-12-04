/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FieldModuleDescent
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Exact derived transport on the étale site of a field

This module re-exports descent for sheaves of modules on the small étale site
of a field, together with the construction that lifts exact additive functors
to derived categories. The coefficient ring may be noncommutative.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace FieldExactTransport
variable (k : Type u) [Field k] (R : Type (u + 1)) [Ring R]
variable [HasWeakSheafify (Spec (CommRingCat.of k)).smallEtaleTopology (ModuleCat.{u + 1} R)]

end FieldExactTransport

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.K0.Ring
public import ReasLib.AlgebraicGeometry.Scheme.K0.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Coherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent.Closure
public import ReasLib.CategoryTheory.DerivedCategory.Bounded.CohomologyIn.K0
public import Mathlib.Algebra.Module.MinimalAxioms

/-!
# The action of perfect-complex K-theory on coherent K-theory

On a Noetherian scheme, derived tensor product gives coherent `K₀'` its canonical module
structure over perfect-complex `K₀`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.K0'

section Action

variable (X : Scheme.{u}) [IsNoetherian X]

end Action

end AlgebraicGeometry.Scheme.K0'

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor
public import ReasLib.CategoryTheory.InverseSystem.Milnor.ShortExact.ModuleCat
public import ReasLib.CategoryTheory.Linear.PrincipalPower
import Mathlib.Tactic.CrossRefAttribute

/-!
# Principal-power towers for cohomological delta functors

Let `H` be a cohomological delta functor from an `R`-linear abelian category to `R`-modules.
When every degree functor is `R`-linear, the canonical short exact rows for powers of a scalar
assemble into a short exact sequence of quotient, cohomology, and torsion towers.  This leaf owns
that construction without mentioning schemes, global sections, or a chosen derived model.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v w

namespace CategoryTheory.CohomologicalDeltaFunctor.PrincipalPower

variable {R : Type w} [CommRing R]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]
variable (H : CohomologicalDeltaFunctor C (ModuleCat.{w} R))
variable [∀ p : ℕ, Functor.Linear R (H.F p).obj]

end CategoryTheory.CohomologicalDeltaFunctor.PrincipalPower

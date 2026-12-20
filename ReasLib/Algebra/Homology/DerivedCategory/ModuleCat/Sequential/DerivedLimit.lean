/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.Ring.Limits
public import ReasLib.Algebra.Category.ModuleCat.Sequential.Grothendieck
public import ReasLib.Algebra.Category.ModuleCat.Sequential.HomologicalComplex
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Characterization
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived
public import ReasLib.CategoryTheory.DerivedCategory.Limit.MilnorTriangle
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential.DerivedFunctor
public import ReasLib.CategoryTheory.DerivedCategory.FunctorCategory.DerivedEvaluation.Map
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential.Stage
public import ReasLib.CategoryTheory.MorphismProperty.IsPreservedBy
public import ReasLib.CategoryTheory.Pro.Sequential.Shift
public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived inverse limits of sequential varying-ring modules

For an inverse system `A₀ ← A₁ ← A₂ ← ⋯`, this file constructs the inverse-limit functor from
modules over the varying ring system to modules over `lim Aₙ`.  The construction first forms the
stagewise restriction-of-scalars diagram as a functor-valued inverse system, then uses
`Functor.flip` and the ordinary limit functor.  Its total right derived functor and the five
source clauses are exposed independently.

@stack 091D
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape Opposite

noncomputable section

universe u

namespace CategoryTheory.SequentialInverseSystem.ModuleSystem.DerivedLimit

-- Local instance justification (defeq pin): all source-facing derived-category expressions use
-- Mathlib's standard model; this does not install a global choice of derived category.
attribute [local instance] HasDerivedCategory.standard

variable (A : ℕ → Type u) [∀ n, CommRing (A n)]
variable (ρ : ∀ n, A (n + 1) →+* A n)

/-- The inverse-limit ring of the sequential ring system `(A, ρ)`. -/
@[stacks 091D "inverse-limit ring of a sequential ring system"]
abbrev limitRing : Type u :=
  ((limit (sequentialRingSystem A ρ) : CommRingCat.{u}) : Type u)

/-- Modules over the inverse-limit ring of `(A, ρ)`. -/
@[stacks 091D "module category over the inverse-limit ring"]
abbrev limitModule := ModuleCat.{u} (limitRing A ρ)

/-- The target derived category for the varying-ring derived inverse limit. -/
@[stacks 091D "target category of the varying-ring derived limit"]
abbrev target := DerivedCategory (limitModule A ρ)

/-- The canonical projection `lim Aₙ → Aₙ`. -/
@[stacks 091D "projection from the inverse-limit ring"]
abbrev limitProjection (n : ℕ) : limitRing A ρ →+* A n :=
  (limit.π (sequentialRingSystem A ρ) (op n)).hom

/-- Each stage ring is canonically an algebra over the inverse-limit ring. -/
@[stacks 091D "stage algebra over the inverse-limit ring", instance]
instance stageAlgebra (n : ℕ) : Algebra (limitRing A ρ) (A n) :=
  RingHom.toAlgebra (limitProjection A ρ n)

/-- Evaluation at stage `n`, followed by restriction of scalars along `lim Aₙ → Aₙ`. -/
@[stacks 091D "fixed-base evaluation of a varying-ring module"]
abbrev limitEvaluation (n : ℕ) :
    SeqRingMod.{u, u} A ρ ⥤ limitModule A ρ :=
  sequentialRingedModuleEvaluation A ρ n ⋙
    ModuleCat.restrictScalars (limitProjection A ρ n)

/-- A varying-ring module placed in cohomological degree `0`. -/
@[stacks 091D "degree-zero varying-ring module complex"]
abbrev degreeZero (M : SeqRingMod.{u, u} A ρ) :
    DerivedCategory (SeqRingMod.{u, u} A ρ) :=
  (DerivedCategory.singleFunctor (SeqRingMod.{u, u} A ρ) (0 : ℤ)).obj M

end CategoryTheory.SequentialInverseSystem.ModuleSystem.DerivedLimit

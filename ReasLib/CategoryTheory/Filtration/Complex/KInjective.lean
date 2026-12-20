/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.Quotient
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# K-Injective Resolutions of Filtered Complexes

The properties of a filtered K-injective model are split into termwise injectivity,
K-injectivity, and quasi-isomorphism on all canonical filtration views. A resolution records
the resolving complex, its comparison morphism, and explicit proofs of these properties.
-/

@[expose] public section

open CategoryTheory.HomologicalComplex.Filtered
open CategoryTheory

noncomputable section

universe w v u

namespace CategoryTheory.FilteredComplex

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- Termwise injectivity of the underlying complex and all stage, quotient, and subquotient
complexes of a filtered complex. -/
@[stacks 0BKI "termwise injective filtered complex"]
class IsTermwiseInjective (J : FilteredComplex A) : Prop where
  /-- The underlying complex is termwise injective. -/
  underlying : ∀ n : ℤ, Injective ((underlying J).X n)
  /-- Every filtration-stage complex is termwise injective. -/
  stage : ∀ p n : ℤ, Injective ((Stage.complex J p).X n)
  /-- Every quotient by a filtration stage is termwise injective. -/
  quotient : ∀ p n : ℤ, Injective ((J.quotient p).X n)
  /-- Every quotient of two comparable filtration stages is termwise injective. -/
  subquotient : ∀ {p q : ℤ} (hpq : p ≤ q) (n : ℤ),
    Injective ((J.subquotient hpq).X n)

/-- K-injectivity of the underlying complex and all stage, quotient, and subquotient complexes
of a filtered complex. -/
@[stacks 0BKI "K-injective filtered complex"]
class IsKInjective (J : FilteredComplex A) : Prop where
  /-- The underlying complex is K-injective. -/
  underlying : CochainComplex.IsKInjective (underlying J)
  /-- Every filtration-stage complex is K-injective. -/
  stage : ∀ p : ℤ, CochainComplex.IsKInjective (Stage.complex J p)
  /-- Every quotient by a filtration stage is K-injective. -/
  quotient : ∀ p : ℤ, (J.quotient p).IsKInjective
  /-- Every quotient of two comparable filtration stages is K-injective. -/
  subquotient : ∀ {p q : ℤ} (hpq : p ≤ q), (J.subquotient hpq).IsKInjective

attribute [instance]
  IsTermwiseInjective.underlying IsTermwiseInjective.stage
  IsTermwiseInjective.quotient IsTermwiseInjective.subquotient
  IsKInjective.underlying IsKInjective.stage IsKInjective.quotient IsKInjective.subquotient

namespace KInjectiveResolution

end KInjectiveResolution

end CategoryTheory.FilteredComplex

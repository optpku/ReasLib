/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import Mathlib.CategoryTheory.Sites.Sheaf
public import ReasLib.CategoryTheory.Sites.Family.Covering

/-!
# Relations between precoverage presentations

This leaf isolates the generic mechanism behind comparisons of precoverages:
if a relation on fixed-target families preserves their generated sieves, then
replacement of covers along that relation preserves the generated topology and
the corresponding set-valued sheaf condition.
-/

@[expose] public section

universe u v w

namespace CategoryTheory.Precoverage

open SemiRepresentableFamily.Over

variable {C : Type u} [Category.{v} C]

/-- A relation between fixed-target families, uniform in the target object. -/
abbrev FamilyRelation (C : Type u) [Category.{v} C] :=
  ∀ {X : C}, SemiRepresentableFamily.Over.{max u v} X →
    SemiRepresentableFamily.Over.{max u v} X → Prop

/-- A family relation preserves generated sieves when related families define
the same sieve on their common target. -/
def FamilyRelation.preservesSieve (R : FamilyRelation C) : Prop :=
  ∀ {X : C} {𝒰 𝒱 : SemiRepresentableFamily.Over.{max u v} X},
    R 𝒰 𝒱 → 𝒰.toSieve = 𝒱.toSieve

/-- Every `K`-cover can be replaced by an `L`-cover related to it by `R`. -/
def coversUpTo (K L : Precoverage C) (R : FamilyRelation C) : Prop :=
  ∀ {X : C} (𝒰 : SemiRepresentableFamily.Over.{max u v} X),
    IsCovering K 𝒰 →
      ∃ 𝒱 : SemiRepresentableFamily.Over.{max u v} X,
        IsCovering L 𝒱 ∧ R 𝒰 𝒱

end CategoryTheory.Precoverage

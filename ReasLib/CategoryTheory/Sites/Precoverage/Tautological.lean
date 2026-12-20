/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.Coverage
public import ReasLib.CategoryTheory.Sites.Precoverage.Comparison

/-!
# Tautological closure of precoverages

This file owns the operation of closing a precoverage under tautological
equivalence of fixed-target covering families.  It is stated for bare
precoverages: coverage and pretopology presentations are downstream views.
-/

@[expose] public section

universe w' w v u

namespace CategoryTheory
namespace Precoverage

open SemiRepresentableFamily.Over

variable {C : Type u} [Category.{v} C]

/-- Every cover of `K` can be replaced by a tautologically equivalent cover
of `L`.  This is the precoverage-level comparison relation underlying the
usual comparison of sheaf conditions. -/
def coversUpToTautologicalEquivalence (K L : Precoverage C) : Prop :=
  K.coversUpTo L fun {_} 𝒰 𝒱 ↦ TautologicallyEquivalent 𝒰 𝒱

/-- The tautological closure of a precoverage consists of all presieves
represented by a family tautologically equivalent to an original covering
family. -/
def tautologicalClosure (K : Precoverage C) : Precoverage C where
  coverings X :=
    { R : Presieve X |
        ∃ 𝒰 𝒱 : SemiRepresentableFamily.Over.{max u v} X,
          IsCovering K 𝒰 ∧ TautologicallyEquivalent 𝒰 𝒱 ∧ 𝒱.toPresieve = R }

/-- A precoverage is tautologically closed if its covering families are closed
under tautological equivalence. -/
class IsTautologicallyClosed (K : Precoverage C) : Prop where
  /-- Covering status is preserved by tautological equivalence. -/
  isCovering_of_tautologicallyEquivalent :
    ∀ {X : C} {𝒰 𝒱 : SemiRepresentableFamily.Over.{max u v} X},
      IsCovering K 𝒰 → TautologicallyEquivalent 𝒰 𝒱 → IsCovering K 𝒱

end Precoverage

namespace Coverage

variable {C : Type u} [Category.{v} C]

end Coverage
end CategoryTheory

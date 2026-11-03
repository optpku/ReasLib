/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.DerivedTower.Restriction
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Sequential.DerivedLimit
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Sequential.Realization
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Cohomology

/-!
# Derived inverse limits of realized module towers

A realization of a varying-ring derived module tower has a derived inverse limit over the inverse
limit ring.  This object is a derived limit of the tower after restriction to that fixed base, so
its isomorphism class and Milnor cohomology sequence depend only on the tower.

@stack 07KZ
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.SequentialInverseSystem.ModuleSystem.DerivedLimit

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.DerivedTower

-- Local instance justification (defeq pin): the comparison uses the standard derived categories
-- on the varying-ring module category and on modules over the inverse-limit ring.
attribute [local instance] HasDerivedCategory.standard

variable {A : ℕ → Type u} [∀ n, CommRing (A n)]
variable {ρ : ∀ n, A (n + 1) →+* A n}

namespace Realization

end Realization

end CategoryTheory.ModuleCat.DerivedTower

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Splitting
public import Mathlib.AlgebraicTopology.SimplicialSet.Splitting
public import Mathlib.CategoryTheory.Widesubcategory
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 017R

# Morphisms between the nondegenerate splittings of simplicial sets

The canonical splitting `SSet.splitting` turns a simplicial map that preserves nondegenerate
simplices into a morphism of split simplicial objects. The generic property-transfer API for
split simplicial objects then applies without a chapter-specific splitting wrapper.
-/

@[expose] public section

open CategoryTheory Opposite Simplicial

universe u

noncomputable section

namespace CategoryTheory.SimplicialObject.Splitting

variable {U : SSet.{u}}

end CategoryTheory.SimplicialObject.Splitting

namespace SSet

/-- A simplicial-set morphism preserves nondegenerate simplices when the image of every
nondegenerate simplex is nondegenerate in the same degree. -/
@[stacks 017S "preservation of nondegenerate simplices"]
def preservesNondegenerate : MorphismProperty SSet.{u} :=
  fun {U V} f ↦ ∀ ⦃n : ℕ⦄ (x : U.nonDegenerate n),
    f.app (op ⦋n⦌) x ∈ V.nonDegenerate n

variable {U V : SSet.{u}}

namespace nonDegenerate

/-- The map on nondegenerate simplices induced by a simplicial-set morphism that preserves
nondegenerate simplices. -/
@[stacks 017S "map on nondegenerate simplices"]
def map (f : U ⟶ V)
    (hPreserves : preservesNondegenerate f)
    (n : ℕ) : U.nonDegenerate n → V.nonDegenerate n :=
  fun x ↦ ⟨f.app (op ⦋n⦌) x, hPreserves x⟩

namespace map

end map

end nonDegenerate

namespace splitting

/-- The distinguished carrier of the canonical splitting is canonically the type of
nondegenerate simplices in each degree. -/
@[stacks 017R "canonical nondegenerate carrier equivalence"]
def nonDegenerateEquiv (U : SSet.{u}) (n : ℕ) :
    U.splitting.N n ≃ U.nonDegenerate n :=
  Equiv.cast (SSet.splitting_N U n)

/-- The canonical morphism between the distinguished summands of the Mathlib splittings in one
degree, transported through the named equivalences with nondegenerate-simplex types. -/
@[stacks 017S "map on splitting summands"]
def summandMap (f : U ⟶ V)
    (hPreserves : preservesNondegenerate f)
    (n : ℕ) : U.splitting.N n ⟶ V.splitting.N n :=
  (Equiv.toIso (nonDegenerateEquiv U n)).hom ≫
    ↾(SSet.nonDegenerate.map f hPreserves n) ≫
      (Equiv.toIso (nonDegenerateEquiv V n)).inv

end splitting

end SSet

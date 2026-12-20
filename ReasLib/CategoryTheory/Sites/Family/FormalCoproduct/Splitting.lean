/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Splitting
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Splitting.Index
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Componentwise
public import ReasLib.CategoryTheory.Sites.Family.FormalCoproduct
import Mathlib.Tactic.CrossRefAttribute

/-!
# Splittings of simplicial semi-representable families

For diagrams of formal coproducts, splitness is detected componentwise on surjections in the
simplex category. Since every such surjection is a composite of degeneracies, it is enough to
test the standard degeneracy operators. Both truncated and untruncated APIs are provided.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open Opposite
open SimplexCategory
open scoped CategoryTheory.SemiRepresentableFamily Simplicial SimplexCategory.Truncated
open Limits.FormalCoproduct
open Limits.FormalCoproduct.Componentwise

namespace SimplicialObject.Truncated.Componentwise

open SemiRepresentableFamily

variable {C : Type u} [Category.{v} C]

/-- The component morphism induced by a degeneracy operator of a truncated simplicial
semi-representable family. -/
@[stacks 0DAU "truncated degeneracy component map"]
abbrev degeneracyMap {n m : ℕ}
    (K : SimplicialObject.Truncated (SR(C)) n) (hm : m < n) (j : Fin (m + 1))
    (a : (K _⦋m,Nat.le_of_lt hm⦌ₙ).index) :
    (K _⦋m,Nat.le_of_lt hm⦌ₙ).obj a ⟶
      (K _⦋m + 1,Nat.succ_le_of_lt hm⦌ₙ).obj
        (componentIndex K
          (SimplexCategory.Truncated.σ n j
            (Nat.succ_le_of_lt hm) (Nat.le_of_lt hm)) a) :=
  componentMap K
    (SimplexCategory.Truncated.σ n j (Nat.succ_le_of_lt hm) (Nat.le_of_lt hm)) a

/-- Every component map induced by a truncated degeneracy operator is an isomorphism. -/
@[stacks 0DAU "componentwise isomorphisms on truncated degeneracies"]
def IsoOnDegeneracies {n : ℕ}
    (K : SimplicialObject.Truncated (SR(C)) n) : Prop :=
  ∀ ⦃m : ℕ⦄ (hm : m < n) (j : Fin (m + 1))
    (a : (K _⦋m,Nat.le_of_lt hm⦌ₙ).index),
    CategoryTheory.IsIso (degeneracyMap K hm j a)

end SimplicialObject.Truncated.Componentwise

namespace SimplicialObject.Componentwise

open SemiRepresentableFamily

variable {C : Type u} [Category.{v} C]

/-- The component morphism induced by a degeneracy operator of a simplicial
semi-representable family. -/
@[stacks 0DAU "degeneracy component map"]
abbrev degeneracyMap (K : SimplicialObject (SR(C)))
    (n : ℕ) (j : Fin (n + 1)) (a : (K _⦋n⦌).index) :
    (K _⦋n⦌).obj a ⟶
      (K _⦋n + 1⦌).obj (componentIndex K (SimplexCategory.σ j) a) :=
  componentMap K (SimplexCategory.σ j) a

/-- Every component map induced by a simplicial degeneracy operator is an isomorphism. -/
@[stacks 0DAU "componentwise isomorphisms on degeneracies"]
def IsoOnDegeneracies (K : SimplicialObject (SR(C))) : Prop :=
  ∀ (n : ℕ) (j : Fin (n + 1)) (a : (K _⦋n⦌).index),
    CategoryTheory.IsIso (degeneracyMap K n j a)

end SimplicialObject.Componentwise

end CategoryTheory

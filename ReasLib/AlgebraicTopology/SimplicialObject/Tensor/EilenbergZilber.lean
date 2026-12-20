/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import ReasLib.Algebra.Category.ModuleCat.Flat
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import Mathlib.AlgebraicTopology.DoldKan.Notations
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import ReasLib.AlgebraicTopology.SimplexCategory.FrontBack
import Mathlib.Tactic.CrossRefAttribute

/-!
# Alexander--Whitney comparison for simplicial objects

The comparison is owned here as an actual chain map.  Its degree-`n` component is the finite sum
over `p + q = n` of the front/back face maps into the corresponding total-tensor summand.  The
chain-map law and quasi-isomorphism are propositions and remain separate proof obligations, while
the map itself is concrete data available to downstream constructions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped DoldKan Simplicial

noncomputable section

universe v u

namespace AlgebraicTopology.AlternatingFaceMapComplex

namespace TensorComparison

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [HasZeroObject C] [(curriedTensor C).Additive]
  [∀ A : C, ((curriedTensor C).obj A).Additive]

/-- The degree-`n` Alexander--Whitney component into the total tensor complex. -/
@[stacks 08QD "Alexander-Whitney degree component"]
def component (X Y : SimplicialObject C) [K[X].HasTensor K[Y]] (n : ℕ) :
    (K[X ⊗ Y]).X n ⟶ (HomologicalComplex.tensorObj K[X] K[Y]).X n :=
  ∑ p : Fin (n + 1),
    let h := Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)
    (X.map (SimplexCategory.frontOfAddEq p (n - p) n h).op ⊗ₘ
      Y.map (SimplexCategory.backOfAddEq p (n - p) n h).op) ≫
      HomologicalComplex.ιTensorObj K[X] K[Y] p (n - p) n h

end TensorComparison

namespace ModuleCat

variable {R : Type u} [CommRing R]

end ModuleCat

end AlgebraicTopology.AlternatingFaceMapComplex

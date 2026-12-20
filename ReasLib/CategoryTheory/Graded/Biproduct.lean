/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Graded.DegreeZero
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Graded direct sums

This leaf records split binary direct sums whose four structural maps have degree zero.
The same data simultaneously determine binary biproducts in the ambient graded category and in
its degree-zero wide subcategory.
-/

@[expose] public section

namespace CategoryTheory

open Limits

universe x w v u

namespace GradedCategory

section

variable {ι : Type x} [DecidableEq ι] [AddMonoid ι]
variable {R : Type w} [Semiring R] {C : Type u} [Category.{v} C] [Preadditive C]
variable [GradedCategory R C ι]

/-- Definition 22.25.4: a split binary direct sum in a graded category whose injections and
projections all have degree zero. -/
@[stacks 09P2]
structure IsGradedDirectSum {x y z : C} (i : x ⟶ z) (j : y ⟶ z) (p : z ⟶ x)
    (q : z ⟶ y) :
    Prop where
  /-- The first injection followed by the first projection is the identity. -/
  i_comp_p : i ≫ p = 𝟙 x
  /-- The first injection followed by the second projection vanishes. -/
  i_comp_q : i ≫ q = 0
  /-- The second injection followed by the first projection vanishes. -/
  j_comp_p : j ≫ p = 0
  /-- The second injection followed by the second projection is the identity. -/
  j_comp_q : j ≫ q = 𝟙 y
  /-- The two projection-injection composites sum to the identity. -/
  total : p ≫ i + q ≫ j = 𝟙 z
  /-- The first injection has degree zero. -/
  i_mem_homDegree_zero : i ∈ GradedCategory.homDegree (R := R) (ι := ι) x z 0
  /-- The second injection has degree zero. -/
  j_mem_homDegree_zero : j ∈ GradedCategory.homDegree (R := R) (ι := ι) y z 0
  /-- The first projection has degree zero. -/
  p_mem_homDegree_zero : p ∈ GradedCategory.homDegree (R := R) (ι := ι) z x 0
  /-- The second projection has degree zero. -/
  q_mem_homDegree_zero : q ∈ GradedCategory.homDegree (R := R) (ι := ι) z y 0

namespace IsGradedDirectSum

variable {x y z : C} {i : x ⟶ z} {j : y ⟶ z} {p : z ⟶ x} {q : z ⟶ y}

/-- The ambient binary bicone determined by graded direct-sum data. -/
def bicone (hds : IsGradedDirectSum (R := R) (ι := ι) i j p q) : BinaryBicone x y where
  pt := z
  fst := p
  snd := q
  inl := i
  inr := j
  inl_fst := hds.i_comp_p
  inl_snd := hds.i_comp_q
  inr_fst := hds.j_comp_p
  inr_snd := hds.j_comp_q

end IsGradedDirectSum

end

end GradedCategory

end CategoryTheory

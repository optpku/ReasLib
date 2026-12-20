/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Rel
public import Mathlib.Data.Set.Function

/-!
# Function graphs and set-valued operators

A subset of a product is the graph of a total function exactly when each first
coordinate has a unique second coordinate. For specified subsets of the domain
and codomain, `ReasLib.isFunctionGraphEquivSubtype` identifies functional graphs
with functions between the corresponding subtypes.

A `SetValuedOperator` can assign any set of values to an input. Its graph records
membership in those value sets, its domain consists of inputs with nonempty
values, and a selection chooses one value at each point of the domain. The
module also defines the range, image, and composition of these operators.
-/

@[expose] public section

namespace ReasLib

/-- A subset of a product is the graph of a total function exactly when each first
coordinate has a unique second coordinate in the subset. -/
theorem exists_eq_range_graph_iff {α β : Type*} (S : Set (α × β)) :
    (∃ f : α → β, S = Set.range (fun x => (x, f x))) ↔
      ∀ x : α, ∃! y : β, (x, y) ∈ S := by
  constructor
  · rintro ⟨f, rfl⟩ x
    refine ⟨f x, ⟨x, rfl⟩, ?_⟩
    intro y hy
    rcases hy with ⟨x', hx'⟩
    have hx : x' = x := by
      simpa using congrArg Prod.fst hx'
    have hy' : f x' = y := by
      simpa using congrArg Prod.snd hx'
    simpa [hx] using hy'.symm
  · intro h
    classical
    let f : α → β := fun x => Classical.choose (ExistsUnique.exists (h x))
    have hf_mem : ∀ x : α, (x, f x) ∈ S := by
      intro x
      exact Classical.choose_spec (ExistsUnique.exists (h x))
    have hf_unique : ∀ (x : α) (y : β), (x, y) ∈ S → y = f x := by
      intro x y hy
      exact (h x).unique hy (hf_mem x)
    refine ⟨f, Set.Subset.antisymm ?_ ?_⟩
    · rintro ⟨x, y⟩ hxy
      refine ⟨x, ?_⟩
      dsimp [f]
      exact Prod.ext rfl (hf_unique x y hxy).symm
    · intro p hp
      rcases hp with ⟨x, hx⟩
      rw [← hx]
      exact hf_mem x


/-- A relation is a functional graph on `A` with values in `B` when every element of `A` has a unique related value and every pair lies in `A ×ˢ B`. -/
def IsFunctionGraph (f : Set (α × β)) (A : Set α) (B : Set β) : Prop :=
  (∀ x ∈ A, ∃! y : β, (x, y) ∈ f) ∧ f ⊆ A ×ˢ B


/-- The range of a relation restricted to a domain `A`. -/
def functionGraphRange (f : Set (α × β)) (A : Set α) : Set β :=
  { y | ∃ x, x ∈ A ∧ (x, y) ∈ f }


/-- A functional graph determines a subtype-valued function on its domain. -/
noncomputable def functionGraphToSubtypeFun (f : Set (α × β)) (A : Set α) (B : Set β)
    (hf : IsFunctionGraph f A B) : {x // x ∈ A} → B := by
  classical
  intro x
  have h := hf.1 x.1 x.2
  refine ⟨Classical.choose h, ?_⟩
  have hmem : (x.1, Classical.choose h) ∈ f := (Classical.choose_spec h).1
  have hAB : (x.1, Classical.choose h) ∈ A ×ˢ B := hf.2 hmem
  exact hAB.2


/-- The subtype-valued function determined by a graph has graph membership at each input. -/
lemma functionGraphToSubtypeFun_mem (f : Set (α × β)) (A : Set α) (B : Set β)
    (hf : IsFunctionGraph f A B) (x : {x // x ∈ A}) :
    (x.1, (functionGraphToSubtypeFun f A B hf x).1) ∈ f := by
  classical
  have h := hf.1 x.1 x.2
  have hmem : (x.1, Classical.choose h) ∈ f := (Classical.choose_spec h).1
  simpa [functionGraphToSubtypeFun, h] using hmem


/-- Every graph value agrees with the subtype-valued function determined by the graph. -/
lemma functionGraphToSubtypeFun_eq_of_mem (f : Set (α × β)) (A : Set α) (B : Set β)
    (hf : IsFunctionGraph f A B) (x : {x // x ∈ A}) {y : β}
    (hy : (x.1, y) ∈ f) :
    y = (functionGraphToSubtypeFun f A B hf x).1 := by
  classical
  have h := hf.1 x.1 x.2
  have huniq : ∀ y, (x.1, y) ∈ f → y = Classical.choose h := (Classical.choose_spec h).2
  have hy' : y = Classical.choose h := huniq y hy
  simpa [functionGraphToSubtypeFun, h] using hy'


/-- A subtype-valued function determines its graph as a set of pairs. -/
def subtypeFunGraph (A : Set α) (B : Set β) (g : {x // x ∈ A} → B) : Set (α × β) :=
  Set.range (fun x => (x.1, (g x).1))


/-- The graph of a subtype-valued function is a functional graph on `A` with values in `B`. -/
lemma subtypeFunGraph_isFunctionGraph (A : Set α) (B : Set β) (g : {x // x ∈ A} → B) :
    IsFunctionGraph (subtypeFunGraph A B g) A B := by
  constructor
  · intro x hx
    refine ⟨(g ⟨x, hx⟩).1, ?_, ?_⟩
    · exact ⟨⟨x, hx⟩, rfl⟩
    · intro y hy
      rcases hy with ⟨x', hx'⟩
      have hxval : x = x'.1 := by
        have := congrArg Prod.fst hx'
        simpa using this.symm
      have hyval : y = (g x').1 := by
        have := congrArg Prod.snd hx'
        simpa using this.symm
      have hx'' : x' = ⟨x, hx⟩ := by
        apply Subtype.ext
        simp [hxval]
      calc
        y = (g x').1 := hyval
        _ = (g ⟨x, hx⟩).1 := by simp [hx'']
  · intro p hp
    rcases hp with ⟨x, rfl⟩
    exact ⟨x.2, (g x).2⟩


/-- Functional graphs on `A` with values in `B` are equivalent to functions from the subtype of `A` to `B`. -/
noncomputable def isFunctionGraphEquivSubtype (A : Set α) (B : Set β) :
    {f : Set (α × β) // IsFunctionGraph f A B} ≃ ({x // x ∈ A} → B) := by
  classical
  refine
    { toFun := ?toFun
      invFun := ?invFun
      left_inv := ?left_inv
      right_inv := ?right_inv }
  · intro f
    exact functionGraphToSubtypeFun f.1 A B f.2
  · intro g
    exact ⟨subtypeFunGraph A B g, subtypeFunGraph_isFunctionGraph A B g⟩
  · intro f
    apply Subtype.ext
    apply Set.ext
    intro p
    rcases p with ⟨x, y⟩
    constructor
    · intro hp
      rcases hp with ⟨x', hx'⟩
      have hmem :
          (x'.1, (functionGraphToSubtypeFun f.1 A B f.2 x').1) ∈ f.1 :=
        functionGraphToSubtypeFun_mem (f := f.1) (A := A) (B := B) (hf := f.2) x'
      simpa [hx'] using hmem
    · intro hp
      have hx : x ∈ A := (f.2.2 hp).1
      have hy :
          y =
            (functionGraphToSubtypeFun f.1 A B f.2 ⟨x, hx⟩).1 :=
        functionGraphToSubtypeFun_eq_of_mem (f := f.1) (A := A) (B := B) (hf := f.2)
          (x := ⟨x, hx⟩) (y := y) hp
      refine ⟨⟨x, hx⟩, ?_⟩
      simp [hy]
  · intro g
    funext x
    apply Subtype.ext
    have hy : (x.1, (g x).1) ∈ subtypeFunGraph A B g := by
      exact ⟨x, rfl⟩
    have hy' :
        (g x).1 =
          (functionGraphToSubtypeFun (subtypeFunGraph A B g) A B
                (subtypeFunGraph_isFunctionGraph A B g) x).1 :=
      functionGraphToSubtypeFun_eq_of_mem (f := subtypeFunGraph A B g) (A := A) (B := B)
        (hf := subtypeFunGraph_isFunctionGraph A B g) (x := x) (y := (g x).1) hy
    exact hy'.symm


end ReasLib

universe u v w

/-- A set-valued operator from `X` to `Y` assigns a subset of `Y` to each element of `X`. -/
abbrev SetValuedOperator (X : Type u) (Y : Type v) : Type (max u v) := X → Set Y

namespace SetValuedOperator

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- The graph of a set-valued operator consists of the pairs `(x, u)` with `u ∈ A x`. -/
def graph (A : SetValuedOperator X Y) : SetRel X Y := { xu | xu.2 ∈ A xu.1 }

/-- A pair `(x, u)` belongs to the graph of `A` exactly when `u` belongs to `A x`. -/
@[simp] theorem mem_graph (A : SetValuedOperator X Y) (x : X) (u : Y) :
    (x, u) ∈ A.graph ↔ u ∈ A x :=
  Iff.rfl

/-- The domain of a set-valued operator `A` is the set of points `x` for which
`A x` is nonempty, equivalently the domain of its graph relation. -/
def dom (A : SetValuedOperator X Y) : Set X :=
  A.graph.dom

/-- A point belongs to the domain exactly when the corresponding value set is nonempty. -/
@[simp]
lemma mem_dom (A : SetValuedOperator X Y) (x : X) :
    x ∈ A.dom ↔ (A x).Nonempty := by
  -- Relational-domain membership is exactly the existence of a value at `x`.
  rfl

/-- A selection of a set-valued operator `A` picks an element of `A x` at each point
`x` of the domain of `A`. -/
abbrev Selection (A : SetValuedOperator X Y) : Type (max u v) := ∀ x : A.dom, A x

/-- A selection takes each point of the domain of `A` to a point of the corresponding value
set. -/
@[simp] theorem selection_apply_mem {A : SetValuedOperator X Y} (T : Selection A)
    (x : A.dom) : (T x : Y) ∈ A x :=
  (T x).property

/-- The range of a set-valued operator `A` is the union of all of its value sets. -/
def range (A : SetValuedOperator X Y) : Set Y := ⋃ x, A x

/-- A point belongs to the range exactly when it lies in the value set `A x` for some `x`. -/
theorem mem_range_iff (A : SetValuedOperator X Y) (y : Y) :
    y ∈ A.range ↔ ∃ x, y ∈ A x := by
  simp [range]

/-- The image `A(C)` of a set `C` under a set-valued operator `A` is the union of
the value sets `A x` for `x ∈ C`. -/
def image (A : SetValuedOperator X Y) (C : Set X) : Set Y := ⋃ x ∈ C, A x

/-- Membership in the image of a set under a set-valued operator is equivalent to belonging to
one of the value sets over that set. -/
@[simp] theorem mem_image (A : SetValuedOperator X Y) (C : Set X) (y : Y) :
    y ∈ A.image C ↔ ∃ x ∈ C, y ∈ A x := by
  simp [image]

/-- The composition of set-valued operators sends `x` to the image of the value set `A x` under
`B`. -/
def comp (B : SetValuedOperator Y Z) (A : SetValuedOperator X Y) : SetValuedOperator X Z :=
  fun x ↦ B.image (A x)

/-- Evaluating the composition of set-valued operators amounts to taking the image of the value
set under the second operator. -/
@[simp] theorem comp_apply (B : SetValuedOperator Y Z) (A : SetValuedOperator X Y) (x : X) :
    B.comp A x = B.image (A x) :=
  rfl

/-- Membership in the composition of set-valued operators is equivalent to the existence of an
intermediate point in the first value set whose image under the second operator contains the
element. -/
@[simp] theorem mem_comp (B : SetValuedOperator Y Z) (A : SetValuedOperator X Y) (x : X) (z : Z) :
    z ∈ B.comp A x ↔ ∃ y ∈ A x, z ∈ B y := by
  simp [comp]

end SetValuedOperator

end

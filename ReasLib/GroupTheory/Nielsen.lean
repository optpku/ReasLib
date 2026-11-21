/-
Copyright (c) 2026 ReasLib contributors. All rights reserved.
-/

module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Logic.Relation

public section

universe u

variable {G : Type u} [Group G]

/-- The elementary Nielsen move `(T1)` inverts one entry of a finite list of group elements. -/
def invert_elementary_nielsen_move (U V : List G) : Prop :=
  ∃ i : ℕ, ∃ hi : i < U.length, V = U.set i (U.get ⟨i, hi⟩)⁻¹

/-- The elementary Nielsen move `(T2)` replaces one entry by its product with a distinct entry. -/
def multiply_elementary_nielsen_move (U V : List G) : Prop :=
  ∃ i j : ℕ, ∃ hi : i < U.length, ∃ hj : j < U.length,
    i ≠ j ∧ V = U.set i (U.get ⟨i, hi⟩ * U.get ⟨j, hj⟩)

/-- The elementary Nielsen move `(T3)` deletes an entry equal to `1`. -/
def delete_elementary_nielsen_move (U V : List G) : Prop :=
  ∃ i : ℕ, ∃ hi : i < U.length, U.get ⟨i, hi⟩ = 1 ∧ V = U.eraseIdx i

/-- An elementary Nielsen move on a finite list is inversion, multiplication by a distinct entry, or deletion of an identity entry. -/
def elementary_nielsen_move (U V : List G) : Prop :=
  invert_elementary_nielsen_move U V ∨
    multiply_elementary_nielsen_move U V ∨
    delete_elementary_nielsen_move U V

/-- A regular elementary Nielsen move is an inversion or multiplication move, excluding deletion. -/
def regular_elementary_nielsen_move (U V : List G) : Prop :=
  invert_elementary_nielsen_move U V ∨ multiply_elementary_nielsen_move U V

/-- A Nielsen transformation is a finite composition of elementary Nielsen moves. -/
abbrev nielsen_transforms_to : List G → List G → Prop :=
  Relation.ReflTransGen elementary_nielsen_move

/-- A regular Nielsen transformation is a finite composition of regular elementary Nielsen moves. -/
abbrev regular_nielsen_transforms_to : List G → List G → Prop :=
  Relation.ReflTransGen regular_elementary_nielsen_move

/-- A singular Nielsen transformation has a regular prefix, one deletion move, and an elementary tail. -/
def singular_nielsen_transforms_to (U V : List G) : Prop :=
  ∃ W₁ W₂ : List G,
    regular_nielsen_transforms_to U W₁ ∧
      delete_elementary_nielsen_move W₁ W₂ ∧
      nielsen_transforms_to W₂ V

private theorem list_entry_set_eq_range_get (U : List G) :
    {x | x ∈ U} = Set.range U.get := by
  ext x
  simp [List.mem_iff_get]

private theorem generated_subgroup_eq_of_perm {U V : List G} (hUV : List.Perm U V) :
    Subgroup.closure {x | x ∈ U} = Subgroup.closure {x | x ∈ V} := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    intro x hx
    exact Subgroup.subset_closure (hUV.subset hx)
  · rw [Subgroup.closure_le]
    intro x hx
    exact Subgroup.subset_closure (hUV.symm.subset hx)

private theorem generated_subgroup_eq_of_invert_elementary_nielsen_move
    {U V : List G} (hUV : invert_elementary_nielsen_move U V) :
    Subgroup.closure {x | x ∈ U} = Subgroup.closure {x | x ∈ V} := by
  rcases hUV with ⟨i, hi, rfl⟩
  let u := U.get ⟨i, hi⟩
  have hU :
      Subgroup.closure {x | x ∈ U} =
        Subgroup.closure {x | x ∈ u :: U.eraseIdx i} := by
    simpa [u] using (generated_subgroup_eq_of_perm (List.getElem_cons_eraseIdx_perm hi)).symm
  have hV :
      Subgroup.closure {x | x ∈ U.set i u⁻¹} =
        Subgroup.closure {x | x ∈ u⁻¹ :: U.eraseIdx i} := by
    simpa [u] using generated_subgroup_eq_of_perm (List.set_perm_cons_eraseIdx hi _)
  calc
    Subgroup.closure {x | x ∈ U} =
        Subgroup.closure {x | x ∈ u :: U.eraseIdx i} := hU
    _ = Subgroup.closure {x | x ∈ u⁻¹ :: U.eraseIdx i} := by
      apply le_antisymm
      · rw [Subgroup.closure_le]
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · have huinv : u⁻¹ ∈ Subgroup.closure {x | x ∈ u⁻¹ :: U.eraseIdx i} :=
            Subgroup.subset_closure (by simp)
          simpa [u] using
            (Subgroup.closure {x | x ∈ u⁻¹ :: U.eraseIdx i}).inv_mem huinv
        · exact Subgroup.subset_closure (by simp [hx])
      · rw [Subgroup.closure_le]
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · have hu : u ∈ Subgroup.closure {x | x ∈ u :: U.eraseIdx i} :=
            Subgroup.subset_closure (by simp)
          simpa [u] using
            (Subgroup.closure {x | x ∈ u :: U.eraseIdx i}).inv_mem hu
        · exact Subgroup.subset_closure (by simp [hx])
    _ = Subgroup.closure {x | x ∈ U.set i u⁻¹} := hV.symm

private theorem generated_subgroup_eq_of_multiply_elementary_nielsen_move
    {U V : List G} (hUV : multiply_elementary_nielsen_move U V) :
    Subgroup.closure {x | x ∈ U} = Subgroup.closure {x | x ∈ V} := by
  rcases hUV with ⟨i, j, hi, hj, hij, rfl⟩
  let u := U.get ⟨i, hi⟩
  let v := U.get ⟨j, hj⟩
  have hU :
      Subgroup.closure {x | x ∈ U} =
        Subgroup.closure {x | x ∈ u :: U.eraseIdx i} := by
    simpa [u] using (generated_subgroup_eq_of_perm (List.getElem_cons_eraseIdx_perm hi)).symm
  have hV :
      Subgroup.closure {x | x ∈ U.set i (u * v)} =
        Subgroup.closure {x | x ∈ u * v :: U.eraseIdx i} := by
    simpa [u, v] using generated_subgroup_eq_of_perm (List.set_perm_cons_eraseIdx hi _)
  have hv_mem : v ∈ U.eraseIdx i := by
    simpa [v] using (List.mem_eraseIdx_iff_getElem.2 ⟨j, hj, hij.symm, rfl⟩)
  calc
    Subgroup.closure {x | x ∈ U} =
        Subgroup.closure {x | x ∈ u :: U.eraseIdx i} := hU
    _ = Subgroup.closure {x | x ∈ u * v :: U.eraseIdx i} := by
      apply le_antisymm
      · rw [Subgroup.closure_le]
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · have huv : u * v ∈ Subgroup.closure {x | x ∈ u * v :: U.eraseIdx i} := Subgroup.subset_closure (by simp)
          have hv : v ∈ Subgroup.closure {x | x ∈ u * v :: U.eraseIdx i} := Subgroup.subset_closure (by simp [hv_mem])
          simpa [u, mul_assoc] using (Subgroup.closure {x | x ∈ u * v :: U.eraseIdx i}).mul_mem huv ((Subgroup.closure {x | x ∈ u * v :: U.eraseIdx i}).inv_mem hv)
        · exact Subgroup.subset_closure (by simp [hx])
      · rw [Subgroup.closure_le]
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · have hu : u ∈ Subgroup.closure {x | x ∈ u :: U.eraseIdx i} := Subgroup.subset_closure (by simp)
          have hv : v ∈ Subgroup.closure {x | x ∈ u :: U.eraseIdx i} := Subgroup.subset_closure (by simp [hv_mem])
          simpa [u, mul_assoc] using (Subgroup.closure {x | x ∈ u :: U.eraseIdx i}).mul_mem hu hv
        · exact Subgroup.subset_closure (by simp [hx])
    _ = Subgroup.closure {x | x ∈ U.set i (u * v)} := hV.symm

private theorem generated_subgroup_eq_of_delete_elementary_nielsen_move
    {U V : List G} (hUV : delete_elementary_nielsen_move U V) :
    Subgroup.closure {x | x ∈ U} = Subgroup.closure {x | x ∈ V} := by
  rcases hUV with ⟨i, hi, hone, rfl⟩
  have hU :
      Subgroup.closure {x | x ∈ U} =
        Subgroup.closure {x | x ∈ U.get ⟨i, hi⟩ :: U.eraseIdx i} := by
    simpa using (generated_subgroup_eq_of_perm (List.getElem_cons_eraseIdx_perm hi)).symm
  refine hU.trans ?_
  rw [hone]
  apply le_antisymm
  · rw [Subgroup.closure_le]
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure hx
  · exact Subgroup.closure_mono (by
      intro x hx
      have hx' : x ∈ U.eraseIdx i := by simpa using hx
      simpa [List.mem_cons] using Or.inr hx')

private theorem generated_subgroup_eq_of_elementary_nielsen_move
    {U V : List G} (hUV : elementary_nielsen_move U V) :
    Subgroup.closure (Set.range U.get) = Subgroup.closure (Set.range V.get) := by
  rcases hUV with hUV | hUV | hUV
  · rw [← list_entry_set_eq_range_get U, ← list_entry_set_eq_range_get V]
    exact generated_subgroup_eq_of_invert_elementary_nielsen_move hUV
  · rw [← list_entry_set_eq_range_get U, ← list_entry_set_eq_range_get V]
    exact generated_subgroup_eq_of_multiply_elementary_nielsen_move hUV
  · rw [← list_entry_set_eq_range_get U, ← list_entry_set_eq_range_get V]
    exact generated_subgroup_eq_of_delete_elementary_nielsen_move hUV

/-- Finite Nielsen transformations preserve the subgroup generated by the entries of a list. -/
theorem generated_subgroup_eq_of_nielsen_transforms_to
    {U V : List G} (hUV : nielsen_transforms_to U V) :
    Subgroup.closure (Set.range U.get) =
      Subgroup.closure (Set.range V.get) := by
  induction hUV using Relation.ReflTransGen.trans_induction_on with
  | refl => rfl
  | single h => exact generated_subgroup_eq_of_elementary_nielsen_move h
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

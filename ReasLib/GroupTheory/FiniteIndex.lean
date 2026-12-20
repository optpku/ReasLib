/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Torsion
public import Mathlib.Data.PNat.Defs
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Index
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.OrderOfElement

/-!
# Finite-index subgroups

In a torsion-free group, a finite-index subgroup meets every
nontrivial subgroup nontrivially. In a finitely generated group,
the action on left cosets shows that there are only finitely many
subgroups of each fixed positive index. Intersecting all subgroups
of a given index produces a characteristic finite-index subgroup
contained in each of them.
-/

public section

universe u

namespace Subgroup

/-- A finite subgroup of a torsion-free group is trivial. -/
private theorem eq_bot_of_finite_of_isMulTorsionFree {G : Type u} [Group G]
    [IsMulTorsionFree G] (K : Subgroup G) [Finite K] : K = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  let xK : K := ⟨x, hx⟩
  have hxK : xK = 1 := (isOfFinOrder_of_finite xK).eq_one'
  exact congrArg (fun y : K => (y : G)) hxK

/-- A finite-index subgroup of a torsion-free group meets every nontrivial subgroup nontrivially. -/
theorem inf_ne_bot_of_finiteIndex_of_ne_bot {G : Type u} [Group G] [IsMulTorsionFree G]
    (H K : Subgroup G) [H.FiniteIndex] (hK : K ≠ ⊥) : H ⊓ K ≠ ⊥ := by
  intro hHK
  have hsub : H.subgroupOf K = ⊥ := by
    rw [Subgroup.subgroupOf_eq_bot, disjoint_iff, hHK]
  have hfinite : Finite (H.subgroupOf K) := by
    rw [hsub]
    infer_instance
  have hK_finite : Finite K :=
    (Subgroup.finite_iff_finite_and_finiteIndex (H.subgroupOf K)).2
      ⟨hfinite, inferInstance⟩
  exact hK (@eq_bot_of_finite_of_isMulTorsionFree G _ _ K hK_finite)

variable {G : Type u} [Group G] [Group.FG G]

/-- A finitely generated group has only finitely many subgroups of any fixed positive index.
Each such subgroup is recovered as a point stabilizer in its permutation action on the left
cosets. A homomorphism into the finite symmetric group is determined by its values on a finite
generating set. -/
theorem finite_setOf_index_eq (n : ℕ+) :
    Set.Finite {H : Subgroup G | H.index = (n : ℕ)} := by
  classical
  obtain ⟨S, hS, hSfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  have : Finite S := hSfin.to_subtype
  have : Finite (G →* Equiv.Perm (Fin (n : ℕ))) := by
    refine Finite.of_injective
      (fun (f : G →* Equiv.Perm (Fin (n : ℕ))) (s : S) => f s) ?_
    intro f g h
    exact MonoidHom.eq_of_eqOn_dense hS (fun x hx => congrFun h ⟨x, hx⟩)
  let stabilizerOf : (G →* Equiv.Perm (Fin (n : ℕ))) × Fin (n : ℕ) → Subgroup G :=
    fun (f, x) => (MulAction.stabilizer (Equiv.Perm (Fin (n : ℕ))) x).comap f
  refine (Set.finite_range stabilizerOf).subset ?_
  intro H hH
  change H.index = (n : ℕ) at hH
  have : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (hH.trans_ne n.ne_zero)
  let e : (G ⧸ H) ≃ Fin (n : ℕ) := Finite.equivFinOfCardEq hH
  let f := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (G ⧸ H))
  let x : G ⧸ H := ((1 : G) : G ⧸ H)
  refine ⟨(f, e x), ?_⟩
  calc
    stabilizerOf (f, e x) = MulAction.stabilizer G x := by
      ext g
      change e ((MulAction.toPermHom G (G ⧸ H) g) (e.symm (e x))) = e x ↔ g • x = x
      rw [e.symm_apply_apply, e.apply_eq_iff_eq]
      rfl
    _ = H := MulAction.stabilizer_quotient H

/-- Every finite-index subgroup of a finitely generated group contains a characteristic
subgroup of finite index. The intersection of all subgroups of index `H.index` is contained
in `H` and is characteristic because automorphisms preserve subgroup index. -/
theorem exists_characteristic_le_of_finiteIndex (H : Subgroup G) [H.FiniteIndex] :
    ∃ K : Subgroup G, K ≤ H ∧ K.Characteristic ∧ K.FiniteIndex := by
  have hIndex : H.index ≠ 0 := FiniteIndex.index_ne_zero
  let n : ℕ+ := ⟨H.index, Nat.pos_of_ne_zero hIndex⟩
  let Fiber := {L : Subgroup G | L.index = H.index}
  have : Finite Fiber := (finite_setOf_index_eq (G := G) n).to_subtype
  let K : Subgroup G := ⨅ L : Fiber, (L : Subgroup G)
  have hKle (L : Fiber) : K ≤ (L : Subgroup G) := iInf_le _ L
  refine ⟨K, hKle ⟨H, rfl⟩, ?_, ?_⟩
  · apply characteristic_iff_le_comap.mpr
    intro φ
    rw [show K = ⨅ L : Fiber, (L : Subgroup G) from rfl, comap_iInf]
    refine le_iInf fun L => ?_
    exact hKle ⟨(L : Subgroup G).comap φ.toMonoidHom,
      ((L : Subgroup G).index_comap_of_surjective φ.surjective).trans L.property⟩
  · exact finiteIndex_iInf fun L => finiteIndex_iff.mpr (L.property.trans_ne hIndex)

end Subgroup

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Process
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.GaloisConnection.Basic

/-!
# Graph inclusion for convex processes

Convex processes on a fixed real coordinate space form a complete lattice
under graph inclusion. The construction identifies each process with its
graph in the interval of convex cones containing the origin, then
transfers the complete lattice along this equivalence.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 39.
-/

public section

namespace ConvexProcess

/-- The singleton graph `{0}` is closed under positive scaling. -/
private lemma originGraphCone_smul_mem {n : ℕ} :
    ∀ ⦃c : ℝ⦄, 0 < c → ∀ ⦃x : (Fin n → ℝ) × (Fin n → ℝ)⦄,
      x ∈ ({0} : Set ((Fin n → ℝ) × (Fin n → ℝ))) → c • x ∈ ({0} : Set ((Fin n → ℝ) × (Fin n → ℝ))) := by
  intro c hc x hx
  simp [Set.mem_singleton_iff.mp hx]

/-- The singleton graph `{0}` is closed under addition. -/
private lemma originGraphCone_add_mem {n : ℕ} :
    ∀ ⦃x : (Fin n → ℝ) × (Fin n → ℝ)⦄,
      x ∈ ({0} : Set ((Fin n → ℝ) × (Fin n → ℝ))) →
        ∀ ⦃y : (Fin n → ℝ) × (Fin n → ℝ)⦄,
          y ∈ ({0} : Set ((Fin n → ℝ) × (Fin n → ℝ))) → x + y ∈ ({0} : Set ((Fin n → ℝ) × (Fin n → ℝ))) := by
  intro x hx y hy
  simp [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]

/-- The minimal zero-containing graph cone. -/
private def originGraphCone (n : ℕ) : ConvexCone ℝ ((Fin n → ℝ) × (Fin n → ℝ)) :=
  { carrier := {0}
    smul_mem' := originGraphCone_smul_mem
    add_mem' := originGraphCone_add_mem }

/-- Every convex-process graph contains the origin graph cone. -/
private lemma originGraphCone_le_graphCone {n : ℕ} (A : ConvexProcess n n) :
    originGraphCone n ≤ ConvexProcess.graphCone A := by
  intro p hp
  have hp0 : p = 0 := by simpa [originGraphCone] using hp
  subst hp0
  simpa [originGraphCone, ConvexProcess.graphCone, SetValuedOperator.graph] using A.zero_mem

/-- Reconstruct a process from a graph cone containing the origin. -/
private def processOfIciCone {n : ℕ}
    (C : Set.Ici (originGraphCone n)) : ConvexProcess n n :=
  ConvexProcess.ofGraphCone
    (fun u => {x | (u, x) ∈ C.1}) C.1 rfl
    (by exact C.property (by simp [originGraphCone]))

/-- Each fiber of the reconstructed process consists of the corresponding section of the cone. -/
private lemma processOfIciCone_toSetValued {n : ℕ}
    (C : Set.Ici (originGraphCone n)) :
    (processOfIciCone C).toSetValued =
      fun u => {x | (u, x) ∈ (C : ConvexCone ℝ ((Fin n → ℝ) × (Fin n → ℝ)))} :=
  rfl

/-- Reconstruct a convex process from a zero-containing graph cone. -/
private lemma exists_processOfIciCone {n : ℕ}
    (C : Set.Ici (originGraphCone n)) :
    ∃ cp : ConvexProcess n n,
      cp.toSetValued = fun u => {x | (u, x) ∈ (C : ConvexCone ℝ ((Fin n → ℝ) × (Fin n → ℝ)))} :=
  ⟨processOfIciCone C, processOfIciCone_toSetValued C⟩

/-- Passing from a convex process to its graph cone and back gives the original process. -/
private lemma processOfIciCone_left_inv {n : ℕ} (A : ConvexProcess n n) :
    processOfIciCone
      ⟨ConvexProcess.graphCone A, originGraphCone_le_graphCone A⟩ = A := by
  apply ext_toSetValued
  exact processOfIciCone_toSetValued _

/-- Passing from a zero-containing graph cone to a process and back gives the original cone. -/
private lemma processOfIciCone_right_inv {n : ℕ}
    (C : Set.Ici (originGraphCone n)) :
    (⟨ConvexProcess.graphCone (processOfIciCone C),
      originGraphCone_le_graphCone (processOfIciCone C)⟩ : Set.Ici (originGraphCone n)) = C := by
  apply Subtype.ext
  ext p
  rcases p with ⟨u, x⟩
  change x ∈ (processOfIciCone C).toSetValued u ↔ (u, x) ∈ (C : ConvexCone ℝ ((Fin n → ℝ) × (Fin n → ℝ)))
  simp [processOfIciCone_toSetValued]

/-- Graph inclusion is antisymmetric on convex processes. -/
private lemma graph_subset_antisymm {n : ℕ} {A B : ConvexProcess n n}
    (hAB : SetValuedOperator.graph A.toSetValued ⊆ SetValuedOperator.graph B.toSetValued)
    (hBA : SetValuedOperator.graph B.toSetValued ⊆ SetValuedOperator.graph A.toSetValued) : A = B := by
  exact eq_of_graph_eq (Set.Subset.antisymm hAB hBA)

/-- Joining with the origin cone gives the complete lattice on cones containing the origin. -/
@[implicit_reducible]
private noncomputable def iciOriginCompleteLattice (n : ℕ) :
    CompleteLattice (Set.Ici (originGraphCone n)) := by
  let lift (C : ConvexCone ℝ ((Fin n → ℝ) × (Fin n → ℝ))) :
      Set.Ici (originGraphCone n) :=
    ⟨originGraphCone n ⊔ C,
      show originGraphCone n ≤ originGraphCone n ⊔ C from le_sup_left⟩
  have gc : GaloisConnection lift (fun C => C.val) := by
    intro C D
    change originGraphCone n ⊔ C ≤ D.val ↔ C ≤ D.val
    exact ⟨le_trans le_sup_right, sup_le D.property⟩
  exact (gc.toGaloisInsertion (fun C => show C.val ≤ originGraphCone n ⊔ C.val from
    le_sup_right)).liftCompleteLattice

/-- A process is equivalent to its graph cone in the interval of cones containing the origin. -/
private def graphEquiv (n : ℕ) : ConvexProcess n n ≃ Set.Ici (originGraphCone n) where
  toFun A := ⟨A.graphCone, originGraphCone_le_graphCone A⟩
  invFun := processOfIciCone
  left_inv := processOfIciCone_left_inv
  right_inv := processOfIciCone_right_inv

/-- Square convex processes form a complete lattice under graph inclusion. -/
@[implicit_reducible]
noncomputable def graphCompleteLattice (n : ℕ) : CompleteLattice (ConvexProcess n n) :=
  @Equiv.completeLattice _ _ (graphEquiv n) (iciOriginCompleteLattice n)

/-- The explicit complete lattice compares convex processes by inclusion of their graphs. -/
theorem graphCompleteLattice_le_iff {n : ℕ} {A B : ConvexProcess n n} :
    (graphCompleteLattice n).le A B ↔
      SetValuedOperator.graph A.toSetValued ⊆ SetValuedOperator.graph B.toSetValued :=
  Iff.rfl

/-- Convex processes on `ℝ^n` form a complete lattice when ordered by graph inclusion. -/
lemma exists_graphCompleteLattice :
    ∀ n : ℕ, ∃ inst : CompleteLattice (ConvexProcess n n),
      ∀ B C, inst.le B C ↔ SetValuedOperator.graph B.toSetValued ⊆ SetValuedOperator.graph C.toSetValued :=
  fun n => ⟨graphCompleteLattice n, fun _ _ => graphCompleteLattice_le_iff⟩

end ConvexProcess

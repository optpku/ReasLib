/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Problems.Rosenbrock
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Overlapping Rosenbrock chains

The disjoint pairs in extendedRosenbrockFunction and the successive pairs
in a chain define distinct objective functions. Here n counts the links,
so the domain has n+1 coordinates.
-/

@[expose] public section

noncomputable section

namespace Rosenbrock

local notation "X" n => EuclideanSpace ℝ (Fin n)

/-- One link of the chain, with the usual factor 100 on the square. -/
def link (a b : ℝ) : ℝ := 100 * (b - a^2)^2 + (1-a)^2

theorem link_eq (x : rosenbrockPoint) : link (x 0) (x 1) = rosenbrockFunction x := rfl

theorem link_nonneg (a b : ℝ) : 0 ≤ link a b := by unfold link; positivity

@[simp] theorem link_zero {a b : ℝ} : link a b = 0 ↔ a = 1 ∧ b = 1 := by
  constructor
  · intro h
    unfold link at h
    have ha : (1-a)^2 = 0 := by nlinarith [sq_nonneg (b-a^2)]
    have he : a = 1 := (sub_eq_zero.mp (sq_eq_zero_iff.mp ha)).symm
    subst a
    norm_num at h
    simpa [sub_eq_zero] using h
  · rintro ⟨rfl, rfl⟩
    norm_num [link]

/-- All adjacent pairs, including the transitions between consecutive blocks. -/
def chain (n : ℕ) (x : X (n+1)) : ℝ :=
  ∑ i : Fin n, link (x i.castSucc) (x i.succ)

theorem chain_nonneg (n : ℕ) (x : X (n+1)) : 0 ≤ chain n x :=
  Finset.sum_nonneg fun _ _ => link_nonneg _ _

theorem chain_zero_iff (n : ℕ) (x : X (n+1)) :
    chain n x = 0 ↔ ∀ i : Fin n, x i.castSucc = 1 ∧ x i.succ = 1 := by
  simp [chain, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => link_nonneg (x (Fin.castSucc i)) (x (Fin.succ i)))]

def ones (n : ℕ) : X n := WithLp.toLp 2 fun _ => 1

@[simp] theorem chain_ones (n : ℕ) : chain n (ones _) = 0 :=
  (chain_zero_iff _ _).mpr fun _ => ⟨rfl,rfl⟩

theorem chain_isMinOn (n : ℕ) : IsMinOn (chain n) Set.univ (ones _) := by
  rw [isMinOn_univ_iff]
  intro x
  rw [chain_ones]
  exact chain_nonneg _ _

/-- At least one link is necessary for uniqueness. -/
theorem chain_eq_zero_iff {n : ℕ} (hn : 0 < n) (x : X (n+1)) :
    chain n x = 0 ↔ x = ones _ := by
  refine ⟨fun h => ?_, fun h => h.symm ▸ chain_ones n⟩
  have hf := (chain_zero_iff n x).mp h
  ext i
  refine Fin.cases ?_ (fun j => (hf j).2) i
  exact (hf ⟨0,hn⟩).1

theorem chain_minimizer_iff {n : ℕ} (hn : 0 < n) (x : X (n+1)) :
    IsMinOn (chain n) Set.univ x ↔ x = ones _ := by
  refine ⟨fun h => ?_, fun h => h.symm ▸ chain_isMinOn n⟩
  exact (chain_eq_zero_iff hn _).mp (le_antisymm
    ((h (Set.mem_univ (ones _))).trans_eq (chain_ones _)) (chain_nonneg _ _))

@[simp] theorem chain_origin (n : ℕ) : chain n 0 = (n:ℝ) := by
  simp [chain, link]

theorem paired_origin (n : ℕ) : extendedRosenbrockFunction n 0 = (n:ℝ) := by
  simp [extendedRosenbrockFunction]

/-- A four-dimensional witness separates the two conventions even at the origin. -/
theorem chain_ne_paired : chain 3 0 ≠ extendedRosenbrockFunction 2 0 := by
  rw [chain_origin, paired_origin]
  norm_num

theorem paired_zero_iff (n : ℕ) (x : EuclideanSpace ℝ (Fin n × Fin 2)) :
    extendedRosenbrockFunction n x = 0 ↔ ∀ i, x (i,0) = 1 ∧ x (i,1) = 1 := by
  change (∑ i : Fin n, link (x (i,0)) (x (i,1))) = 0 ↔ _
  simp [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => link_nonneg (x (i,0)) (x (i,1)))]

end Rosenbrock

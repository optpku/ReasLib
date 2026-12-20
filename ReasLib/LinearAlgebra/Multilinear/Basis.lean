/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-! # Expansion of a multilinear map in bases of its arguments -/

public section

open Finset Module

variable {R J F : Type*} [CommSemiring R] [Fintype J] [DecidableEq J]
  {E : J → Type*} [∀ k, AddCommMonoid (E k)] [∀ k, Module R (E k)]
  [AddCommMonoid F] [Module R F] {ι : J → Type*} [∀ k, Fintype (ι k)]

/-- Expand all arguments at once. Each slot may have its own finite basis. -/
theorem MultilinearMap.apply_eq_sum_basis (A : MultilinearMap R E F)
    (b : ∀ k, Basis (ι k) R (E k)) (v : ∀ k, E k) :
    A v = ∑ i : ∀ k, ι k, (∏ k, (b k).repr (v k) (i k)) • A (fun k => b k (i k)) := by
  let c (k : J) (i : ι k) := (b k).repr (v k) i
  calc
    _ = A (fun k => ∑ i, c k i • b k i) :=
      congrArg A (funext fun k => ((b k).sum_repr (v k)).symm)
    _ = ∑ i : ∀ k, ι k, A (fun k => c k (i k) • b k (i k)) :=
      A.map_sum (g := fun k i => c k i • b k i)
    _ = _ := sum_congr rfl fun i _ => A.map_smul_univ (fun k => c k (i k)) _

end

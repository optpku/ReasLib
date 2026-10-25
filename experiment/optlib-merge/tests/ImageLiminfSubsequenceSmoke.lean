import ReasLib
import experiment.«optlib-merge».tests.ImageLiminfSubsequenceRecovery
noncomputable section
open Set Filter Topology OptlibRecovery.ImageLiminf

-- The source-selected sequence, not an arbitrary canonical witness, starts at zero.
example (A : real_liminf) (x : ℝ) (H : lim_inf A = x) : Aφ H 0 = 0 := rfl

-- Its actual recursive choice has the original at-least-one increment specification.
example (A : real_liminf) (x : ℝ) (H : lim_inf A = x) (n : ℕ) :
    1+Aφ H n ≤ Aφ H (n+1) :=
  (Aφ_n H n (Aφ H n)).choose_spec.1

-- The preserved source choice itself converges; existence-only canonical recovery is separate.
example (A : real_liminf) (x : ℝ) (H : lim_inf A = x) :
    Tendsto (A.x ∘ Aφ H) atTop (𝓝 x) :=
  α_subseq_converge (Aφ_sub H)

-- The squeeze contract leaves the first value completely unconstrained.
example : Tendsto (fun n : ℕ => if n = 0 then (100 : ℝ) else 0) atTop (𝓝 0) := by
  apply α_subseq_converge
  intro k
  simp only [Nat.succ_ne_zero, if_false, zero_add, mem_Ioo]
  constructor
  · simpa only [zero_sub] using neg_neg_of_pos (succ_ge_zero k)
  · exact succ_ge_zero k

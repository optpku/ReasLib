module

public import ReasLib.Optimization.Algorithms.AlternatingMinimization.Scheme

@[expose] public section

universe v

section

variable {p : ℕ} {Ei : Fin p → Type v}

/- The mixed block state uses the next iterate before the active block, the candidate at the
active block, and the current iterate after it. -/
#check (alternating_minimization_partial_state :
  (xk xNext : (i : Fin p) → Ei i) → (i : Fin p) → Ei i → (j : Fin p) → Ei j)

/- At the active block, `alternating_minimization_partial_state xk xNext i xi` takes the candidate
value `xi`. -/
#check (alternating_minimization_partial_state_apply_self :
  ∀ (xk xNext : (i : Fin p) → Ei i) (i : Fin p) (xi : Ei i),
    alternating_minimization_partial_state xk xNext i xi i = xi)

#check (alternating_minimization_partial_state_base :
  ∀ (xk : (i : Fin p) → Ei i) (i : Fin p) (xi : Ei i),
    alternating_minimization_partial_state xk xk i xi = Function.update xk i xi)

#check (alternating_minimization_block_objective :
  (((i : Fin p) → Ei i) → EReal) →
    (xk xNext : (i : Fin p) → Ei i) → (i : Fin p) → Ei i → EReal)

#check (alternating_minimization_block_objective_apply :
  ∀ (F : ((i : Fin p) → Ei i) → EReal)
    (xk xNext : (i : Fin p) → Ei i) (i : Fin p) (xi : Ei i),
    alternating_minimization_block_objective F xk xNext i xi =
      F (alternating_minimization_partial_state xk xNext i xi))

#check (alternating_minimization_block_objective_base_apply :
  ∀ (F : ((i : Fin p) → Ei i) → EReal)
    (xk : (i : Fin p) → Ei i) (i : Fin p) (xi : Ei i),
    alternating_minimization_block_objective F xk xk i xi = F (Function.update xk i xi))

/- Algorithm 14.1: a sequence of block vectors `x^k` follows the alternating minimization method
for `F` when `x^0 ∈ dom(F)` and, for every outer iteration `k` and every zero-based block
`i : Fin p` corresponding to textbook block `i + 1`, the updated block `x_i^(k+1)` minimizes the
mixed subproblem
`xi ↦ F(x_1^(k+1), ..., x_(i-1)^(k+1), xi, x_(i+1)^k, ..., x_p^k)`. -/
#check (is_alternating_minimization_trajectory :
  (((i : Fin p) → Ei i) → EReal) → (ℕ → (i : Fin p) → Ei i) → Prop)

#check (alternating_minimization_trajectory_zero_fact :
  ∀ {F : ((i : Fin p) → Ei i) → EReal} {x : ℕ → (i : Fin p) → Ei i},
    [is_alternating_minimization_trajectory F x] → Fact (x 0 ∈ effective_domain F))

#check (is_alternating_minimization_trajectory_zero :
  ∀ {F : ((i : Fin p) → Ei i) → EReal} {x : ℕ → (i : Fin p) → Ei i},
    is_alternating_minimization_trajectory F x → x 0 ∈ effective_domain F)

#check (is_alternating_minimization_trajectory_step :
  ∀ {F : ((i : Fin p) → Ei i) → EReal} {x : ℕ → (i : Fin p) → Ei i},
    is_alternating_minimization_trajectory F x → ∀ (k : ℕ) (i : Fin p),
      IsMinOn
        (alternating_minimization_block_objective F (x k) (x (k + 1)) i)
        Set.univ
        (x (k + 1) i))

end

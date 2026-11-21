module

public import ReasLib.Optimization.Algorithms.ProximalGradient.Block
public import ReasLib.Algebra.Group.BlockUpdate

@[expose] public section

noncomputable section

universe v

open scoped BlockUpdate

section

section

variable {p : ℕ} {Ei : Fin p → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]
variable [∀ i, ProperSpace (Ei i)]

variable {f : ((i : Fin p) → Ei i) → EReal} {g : (i : Fin p) → Ei i → EReal}
variable {block_gradient : (i : Fin p) → ((j : Fin p) → Ei j) → Ei i}
variable {XStar : Set ((i : Fin p) → Ei i)} {FOpt : ℝ}
variable {Lf : NNReal} {Li : (i : Fin p) → PosReal}

/-- Starting from an outer iterate `x^k`, the inner stage `x^{k,i}` of the cyclic block
proximal-gradient method is obtained by successively applying the first `min i p` one-block
updates in cyclic order. -/
def cyclic_block_proximal_gradient_inner_iterate
    (hproblem : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li)
    (xk : (i : Fin p) → Ei i) (i : ℕ) : (j : Fin p) → Ei j :=
  Fin.foldl (min i p)
    (fun x j ↦
      let i' : Fin p := Fin.castLE (Nat.min_le_right i p) j
      let xi' : Ei i' := hproblem.prox_point (Li i') i' x
      block_coordinate_update x i' (xi' - x i'))
    xk

/-- For an initial point in the interior of the effective domain, this recursive sequence
starts at that point and advances each step by a full cycle of block updates. -/
def cyclic_block_proximal_gradient_method
    (hproblem : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li)
    (x0 : interior (effective_domain f)) : ℕ → ((i : Fin p) → Ei i)
  | 0 => x0
  | k + 1 =>
      cyclic_block_proximal_gradient_inner_iterate hproblem
        (cyclic_block_proximal_gradient_method hproblem x0 k) p

section

variable (hproblem : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li)
variable (x0 : interior (effective_domain f))

/-- The initial inner stage of a CBPG cycle is the current outer iterate. -/
@[simp] theorem cyclic_block_proximal_gradient_inner_iterate_zero
    (xk : (i : Fin p) → Ei i) :
    cyclic_block_proximal_gradient_inner_iterate hproblem xk 0 = xk := by
  simp [cyclic_block_proximal_gradient_inner_iterate]

/-- The prefix fold of length `i` agrees with the inner iterate at stage `i`. -/
lemma cyclic_block_proximal_gradient_prefix_fold_eq_inner_iterate
    (xk : (i : Fin p) → Ei i) {i : ℕ} (hi : i < p) :
    Fin.foldl i
      (fun x j ↦
        let i' : Fin p := j.castSucc.castLE (Nat.succ_le_of_lt hi)
        let xi' : Ei i' := hproblem.prox_point (Li i') i' x
        block_coordinate_update x i' (xi' - x i'))
      xk =
    cyclic_block_proximal_gradient_inner_iterate hproblem xk i := by
    calc
    Fin.foldl i
        (fun x j ↦
          let i' : Fin p := j.castSucc.castLE (Nat.succ_le_of_lt hi)
          let xi' : Ei i' := hproblem.prox_point (Li i') i' x
          block_coordinate_update x i' (xi' - x i'))
        xk =
      Fin.foldl i
        (fun x j ↦
          let i' : Fin p := Fin.castLE (Nat.le_of_lt hi) j
          let xi' : Ei i' := hproblem.prox_point (Li i') i' x
          block_coordinate_update x i' (xi' - x i'))
        xk := by
      congr with x j
    _ =
      cyclic_block_proximal_gradient_inner_iterate hproblem xk i := by
      simpa [cyclic_block_proximal_gradient_inner_iterate] using!
        congrArg (fun F => F xk) <|
          (Fin.foldl_congr
            (w := Nat.min_eq_left (Nat.le_of_lt hi))
            (f := fun x j ↦
              let i' : Fin p := Fin.castLE (Nat.min_le_right i p) j
              let xi' : Ei i' := hproblem.prox_point (Li i') i' x
              block_coordinate_update x i' (xi' - x i'))).symm

/-- The final index selected by the `(i + 1)`-stage fold is the block
`⟨i, hi⟩`. -/
lemma cyclic_block_proximal_gradient_last_cast_eq
    {i : ℕ} (hi : i < p) :
    Fin.castLE (Nat.succ_le_of_lt hi) (Fin.last i) = (⟨i, hi⟩ : Fin p) := by
  -- The last element of `Fin (i + 1)` has value `i`, so the cast lands in the expected block.
  rfl

/-- Advancing one inner stage applies the one-block update in the next cyclic block. -/
theorem cyclic_block_proximal_gradient_inner_iterate_succ
    (xk : (i : Fin p) → Ei i) {i : ℕ} (hi : i < p) :
    let i' : Fin p := ⟨i, hi⟩
    let x' := cyclic_block_proximal_gradient_inner_iterate hproblem xk i
    let xi' : Ei i' := hproblem.prox_point (Li i') i' x'
    cyclic_block_proximal_gradient_inner_iterate hproblem xk (i + 1) =
      x' + 𝒰[i'] (xi' - x' i') := by
  have hsucc :
      cyclic_block_proximal_gradient_inner_iterate hproblem xk (i + 1) =
        Fin.foldl (i + 1)
          (fun x j ↦
            let i' : Fin p := Fin.castLE (Nat.succ_le_of_lt hi) j
            let xi' : Ei i' := hproblem.prox_point (Li i') i' x
            block_coordinate_update x i' (xi' - x i'))
          xk := by
      simpa [cyclic_block_proximal_gradient_inner_iterate] using!
      congrArg (fun F => F xk) <|
        (Fin.foldl_congr
          (w := Nat.min_eq_left (Nat.succ_le_of_lt hi))
          (f := fun x j ↦
            let i' : Fin p := Fin.castLE (Nat.min_le_right (i + 1) p) j
            let xi' : Ei i' := hproblem.prox_point (Li i') i' x
            block_coordinate_update x i' (xi' - x i')))
  rw [hsucc, Fin.foldl_succ_last,
    cyclic_block_proximal_gradient_prefix_fold_eq_inner_iterate
      (hproblem := hproblem) (Li := Li) xk hi,
    cyclic_block_proximal_gradient_last_cast_eq (p := p) hi]
  rfl

/-- The outer sequence starts at the prescribed initial point. -/
@[simp] theorem cyclic_block_proximal_gradient_method_zero :
    cyclic_block_proximal_gradient_method hproblem x0 0 = x0 :=
  rfl

/-- At each outer iteration, the initial inner stage agrees with the current outer iterate. -/
@[simp] theorem cyclic_block_proximal_gradient_method_inner_zero (k : ℕ) :
    cyclic_block_proximal_gradient_inner_iterate hproblem (cyclic_block_proximal_gradient_method hproblem x0 k) 0 =
      cyclic_block_proximal_gradient_method hproblem x0 k := by
  simp

/-- For `i < p`, the next inner stage applies the prox-gradient update in block `⟨i, hi⟩`. -/
theorem cyclic_block_proximal_gradient_method_inner_succ
    (k : ℕ) {i : ℕ} (hi : i < p) :
    let i' : Fin p := ⟨i, hi⟩
    let xi' : Ei i' := hproblem.prox_point (Li i') i'
      (cyclic_block_proximal_gradient_inner_iterate hproblem
        (cyclic_block_proximal_gradient_method hproblem x0 k) i)
    cyclic_block_proximal_gradient_inner_iterate hproblem
        (cyclic_block_proximal_gradient_method hproblem x0 k) (i + 1) =
      (cyclic_block_proximal_gradient_inner_iterate hproblem
        (cyclic_block_proximal_gradient_method hproblem x0 k) i) +
        𝒰[i'] (xi' - (cyclic_block_proximal_gradient_inner_iterate hproblem
          (cyclic_block_proximal_gradient_method hproblem x0 k) i) i') := by
  simpa using
    cyclic_block_proximal_gradient_inner_iterate_succ hproblem
      (cyclic_block_proximal_gradient_method hproblem x0 k) hi

/-- Each outer iterate is the terminal inner stage of the preceding full block cycle. -/
theorem cyclic_block_proximal_gradient_method_succ (k : ℕ) :
    cyclic_block_proximal_gradient_method hproblem x0 (k + 1) =
      cyclic_block_proximal_gradient_inner_iterate hproblem
        (cyclic_block_proximal_gradient_method hproblem x0 k) p :=
  rfl

end

end

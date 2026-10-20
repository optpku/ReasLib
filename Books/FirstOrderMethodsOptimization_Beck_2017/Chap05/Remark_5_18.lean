module

public import ReasLib.Analysis.Convex.Conjugate.NegativeEntropy

#check (l1_norm_eq_one_of_mem_stdSimplex : ∀ {n : ℕ} {x : WithLp 1 (Fin n → ℝ)} (_ : x ∈ (Set.preimage (WithLp.ofLp : WithLp 1 (Fin n → ℝ) → Fin n → ℝ) (stdSimplex ℝ (Fin n)))),
    ‖x‖ = 1)

#check (l1_norm_sq_eq_one_of_mem_stdSimplex : ∀ {n : ℕ} {x : WithLp 1 (Fin n → ℝ)} (_ : x ∈ (Set.preimage (WithLp.ofLp : WithLp 1 (Fin n → ℝ) → Fin n → ℝ) (stdSimplex ℝ (Fin n)))),
    ‖x‖ ^ (2 : ℕ) = 1)

#check (negative_entropy_sub_alpha_l1Square_eq_sub_alpha_of_mem_stdSimplex : ∀ {n : ℕ} (α : ℝ) {x : WithLp 1 (Fin n → ℝ)} (_ : x ∈ (Set.preimage (WithLp.ofLp : WithLp 1 (Fin n → ℝ) → Fin n → ℝ) (stdSimplex ℝ (Fin n)))),
    (negative_entropy_on_stdSimplex n (WithLp.ofLp x)).toReal - α * ‖x‖ ^ (2 : ℕ) =
      (negative_entropy_on_stdSimplex n (WithLp.ofLp x)).toReal - α)

#check (negative_entropy_sub_alpha_l1Square_eqOn_sub_alpha_stdSimplex : ∀ {n : ℕ} (α : ℝ),
    Set.EqOn
      (fun x : WithLp 1 (Fin n → ℝ) ↦
        (negative_entropy_on_stdSimplex n (WithLp.ofLp x)).toReal - α * ‖x‖ ^ (2 : ℕ))
      (fun x : WithLp 1 (Fin n → ℝ) ↦ (negative_entropy_on_stdSimplex n (WithLp.ofLp x)).toReal - α)
      (Set.preimage (WithLp.ofLp : WithLp 1 (Fin n → ℝ) → Fin n → ℝ) (stdSimplex ℝ (Fin n))))

/- Remark 5.18: convexity of the shifted negative entropy. -/
#check (negative_entropy_sub_alpha_l1Square_convexOn_stdSimplex : ∀ {n : ℕ} (α : ℝ),
    ConvexOn ℝ (Set.preimage (WithLp.ofLp : WithLp 1 (Fin n → ℝ) → Fin n → ℝ) (stdSimplex ℝ (Fin n)))
      (fun x : WithLp 1 (Fin n → ℝ) ↦
        (negative_entropy_on_stdSimplex n (WithLp.ofLp x)).toReal - α * ‖x‖ ^ (2 : ℕ)))

#check (entropyValue_singleVertex : ∀ {n : ℕ} (i : Fin n),
    (negative_entropy_on_stdSimplex n (Pi.single i (1 : ℝ))).toReal = 0)

#check (twoVertexMidpoint_apply : ∀ {n : ℕ} (i0 i1 : Fin n) (_ : i0 ≠ i1) (i : Fin n),
    (((1 / 2 : ℝ) • (PiLp.single 1 i0 (1 : ℝ) : WithLp 1 (Fin n → ℝ)) +
        (1 / 2 : ℝ) • (PiLp.single 1 i1 (1 : ℝ) : WithLp 1 (Fin n → ℝ))) i) =
      if i = i0 ∨ i = i1 then (1 / 2 : ℝ) else 0)

#check (twoVertexDifference_apply : ∀ {n : ℕ} (i0 i1 : Fin n) (_ : i0 ≠ i1) (i : Fin n),
    (((PiLp.single 1 i0 (1 : ℝ) : WithLp 1 (Fin n → ℝ)) - (PiLp.single 1 i1 (1 : ℝ) : WithLp 1 (Fin n → ℝ))) i) =
      if i = i0 then 1 else if i = i1 then (-1 : ℝ) else 0)

#check (entropyValue_twoVertexMidpoint : ∀ {n : ℕ} (i0 i1 : Fin n) (_ : i0 ≠ i1),
    (negative_entropy_on_stdSimplex n
      (WithLp.ofLp ((1 / 2 : ℝ) • (PiLp.single 1 i0 (1 : ℝ) : WithLp 1 (Fin n → ℝ)) +
        (1 / 2 : ℝ) • (PiLp.single 1 i1 (1 : ℝ) : WithLp 1 (Fin n → ℝ))))).toReal = - Real.log 2)

#check (l1Norm_twoVertexDifference : ∀ {n : ℕ} (i0 i1 : Fin n) (_ : i0 ≠ i1),
    ‖(PiLp.single 1 i0 (1 : ℝ) : WithLp 1 (Fin n → ℝ)) - (PiLp.single 1 i1 (1 : ℝ) : WithLp 1 (Fin n → ℝ))‖ = 2)

#check (not_two_strongConvexOn_negative_entropy_sub_two_l1Square : ∀ {n : ℕ} (_ : 1 < n),
    ¬ StrongConvexOn (Set.preimage (WithLp.ofLp : WithLp 1 (Fin n → ℝ) → Fin n → ℝ) (stdSimplex ℝ (Fin n))) 2
        (fun x : WithLp 1 (Fin n → ℝ) ↦
          (negative_entropy_on_stdSimplex n (WithLp.ofLp x)).toReal - 2 * ‖x‖ ^ (2 : ℕ)))

/- Remark 5.18: failure of the universal strong-convexity claim. -/
#check (not_forall_pos_strongConvexOn_negative_entropy_sub_alpha_l1Square : ∀ {n : ℕ} (_ : 1 < n),
    ¬ ∀ α > 0,
      StrongConvexOn (Set.preimage (WithLp.ofLp : WithLp 1 (Fin n → ℝ) → Fin n → ℝ) (stdSimplex ℝ (Fin n))) α
        (fun x : WithLp 1 (Fin n → ℝ) ↦
          (negative_entropy_on_stdSimplex n (WithLp.ofLp x)).toReal - α * ‖x‖ ^ (2 : ℕ)))

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib
public import ReasLib.Optimization.FourierMotzkin

/-!
# Farkas certificates for finite linear systems

A Farkas certificate for `A *ᵥ x ≤ b` is a nonnegative row multiplier
that annihilates `A` and pairs negatively with `b`. Such a multiplier
excludes feasibility. Over a linearly ordered field, Fourier–Motzkin
elimination lifts a certificate from the reduced system and proves the
converse by induction on the number of variables.

The module also gives multiplier criteria for mixed systems, nonnegative
solutions of equality systems, and strict homogeneous inequalities. For a
nonempty inequality system, validity of an inequality is characterized by
a nonnegative row multiplier.
-/

open scoped BigOperators Matrix

@[expose] public section

variable {𝕜 : Type*}

section CertificateData

variable [Preorder 𝕜] [NonUnitalNonAssocSemiring 𝕜]

/-- A Farkas certificate for infeasibility of `A *ᵥ x ≤ b`. -/
structure IsFarkasCertificate
    {m n : Type*} [Fintype m]
    (A : Matrix m n 𝕜) (b : m → 𝕜) (u : m → 𝕜) : Prop where
  /-- The multiplier vector is componentwise nonnegative. -/
  nonneg : 0 ≤ u
  /-- The multiplier annihilates the coefficient matrix. -/
  annihilates : u ᵥ* A = 0
  /-- The multiplier evaluates negatively on the right-hand side. -/
  negative_rhs : u ⬝ᵥ b < 0

/-- Construct a Farkas certificate from its three defining inequalities. -/
def mkFarkasCertificate
    {m n : Type*} [Fintype m] [Preorder 𝕜] [NonUnitalNonAssocSemiring 𝕜]
    {A : Matrix m n 𝕜} {b : m → 𝕜} {u : m → 𝕜}
    (nonneg : 0 ≤ u) (annihilates : u ᵥ* A = 0) (negative_rhs : u ⬝ᵥ b < 0) :
    IsFarkasCertificate A b u :=
  ⟨nonneg, annihilates, negative_rhs⟩

/-- Finite row and column equivalences preserve feasibility of a linear inequality system. -/
lemma exists_solution_reindex_iff
    {m l n o : Type*} [Fintype n] [Fintype o]
    (em : m ≃ l) (en : n ≃ o) (A : Matrix m n 𝕜) (b : m → 𝕜) :
    (∃ x : o → 𝕜, A.reindex em en *ᵥ x ≤ b ∘ em.symm) ↔ ∃ x : n → 𝕜, A *ᵥ x ≤ b := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x ∘ en, ?_⟩
    intro i
    have hmul :
        (A.reindex em en *ᵥ x) (em i) = (A *ᵥ (x ∘ en)) i := by
      simpa [Matrix.reindex_apply] using
        congrFun (Matrix.submatrix_mulVec_equiv A x em.symm en.symm) (em i)
    exact hmul ▸ by simpa using hx (em i)
  · rintro ⟨x, hx⟩
    refine ⟨x ∘ en.symm, ?_⟩
    intro i
    have hmul :
        (A.reindex em en *ᵥ (x ∘ en.symm)) i = (A *ᵥ x) (em.symm i) := by
      calc
        (A.reindex em en *ᵥ (x ∘ en.symm)) i
            = (A *ᵥ ((x ∘ en.symm) ∘ en)) (em.symm i) := by
                simpa [Matrix.reindex_apply] using
                  congrFun (Matrix.submatrix_mulVec_equiv A (x ∘ en.symm) em.symm en.symm) i
        _ = (A *ᵥ x) (em.symm i) := by
              rw [show (x ∘ en.symm) ∘ en = x by
                funext j
                simp]
    exact hmul.symm ▸ by simpa using hx (em.symm i)

/-- Row and column equivalences transport Farkas certificates. -/
lemma isFarkasCertificate_reindex
    {m l n o : Type*} [Fintype m] [Fintype l]
    (em : m ≃ l) (en : n ≃ o) {A : Matrix m n 𝕜} {b : m → 𝕜} {u : m → 𝕜}
    (hu : IsFarkasCertificate A b u) :
    IsFarkasCertificate (A.reindex em en) (b ∘ em.symm) (u ∘ em.symm) where
  nonneg i := hu.nonneg (em.symm i)
  annihilates := by
    ext j
    have hmul :
        ((u ∘ em.symm) ᵥ* A.reindex em en) j = (u ᵥ* A) (en.symm j) := by
      calc
        ((u ∘ em.symm) ᵥ* A.reindex em en) j
            = (((u ∘ em.symm) ∘ em) ᵥ* A) (en.symm j) := by
                simpa [Matrix.reindex_apply] using
                  congrFun (Matrix.submatrix_vecMul_equiv A (u ∘ em.symm) em.symm en.symm) j
        _ = (u ᵥ* A) (en.symm j) := by
              rw [show (u ∘ em.symm) ∘ em = u by
                funext i
                simp]
    exact hmul.trans <| by simpa using congrFun hu.annihilates (en.symm j)
  negative_rhs := by
    have hdot : (u ∘ em.symm) ⬝ᵥ (b ∘ em.symm) = u ⬝ᵥ b := by
      change ∑ x, u (em.symm x) * b (em.symm x) = ∑ i, u i * b i
      simpa using (em.symm.sum_comp fun i ↦ u i * b i)
    rw [hdot]
    exact hu.negative_rhs

/-- Farkas certificates descend along inverse matrix reindexing. -/
lemma isFarkasCertificate_of_reindex
    {m l n o : Type*} [Fintype m] [Fintype l]
    (em : m ≃ l) (en : n ≃ o) {A : Matrix m n 𝕜} {b : m → 𝕜} {u : l → 𝕜}
    (hu : IsFarkasCertificate (A.reindex em en) (b ∘ em.symm) u) :
    IsFarkasCertificate A b (u ∘ em) := by
  refine
    { nonneg := fun i ↦ hu.nonneg (em i)
      annihilates := ?_
      negative_rhs := ?_ }
  · ext j
    have hmul : (u ᵥ* A.reindex em en) (en j) = ((u ∘ em) ᵥ* A) j := by
      simpa [Function.comp, Equiv.symm_apply_apply, Matrix.reindex_apply] using
        congrFun (Matrix.submatrix_vecMul_equiv A u em.symm en.symm) (en j)
    exact hmul.symm.trans <| by simpa using congrFun hu.annihilates (en j)
  · have hdot : (u ∘ em) ⬝ᵥ b = u ⬝ᵥ (b ∘ em.symm) := by
      change ∑ i, u (em i) * b i = ∑ x, u x * b (em.symm x)
      simpa using (em.sum_comp fun x ↦ u x * b (em.symm x))
    rw [hdot]
    exact hu.negative_rhs

/-- Existence of a Farkas certificate is invariant under finite matrix reindexing. -/
lemma exists_isFarkasCertificate_reindex_iff
    {m l n o : Type*} [Fintype m] [Fintype l]
    (em : m ≃ l) (en : n ≃ o) (A : Matrix m n 𝕜) (b : m → 𝕜) :
    (∃ u : l → 𝕜, IsFarkasCertificate (A.reindex em en) (b ∘ em.symm) u) ↔
      ∃ u : m → 𝕜, IsFarkasCertificate A b u := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u ∘ em, isFarkasCertificate_of_reindex em en hu⟩
  · rintro ⟨u, hu⟩
    exact ⟨u ∘ em.symm, isFarkasCertificate_reindex em en hu⟩

end CertificateData

section OrderedRing

variable [Ring 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- A Farkas certificate rules out every feasible solution. -/
lemma farkas_certificate_excludes_solution
    {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n 𝕜} {b u : m → 𝕜} (hu : IsFarkasCertificate A b u) :
    ¬ ∃ x : n → 𝕜, A *ᵥ x ≤ b := by
  -- Compare the weighted left-hand side against the weighted right-hand side.
  intro hx
  rcases hx with ⟨x, hx⟩
  have hle : u ⬝ᵥ (A *ᵥ x) ≤ u ⬝ᵥ b :=
    dotProduct_le_dotProduct_of_nonneg_left hx hu.nonneg
  -- Rewrite the weighted left-hand side using the annihilation hypothesis.
  have hzero : u ⬝ᵥ (A *ᵥ x) = 0 := by
    rw [Matrix.dotProduct_mulVec, hu.annihilates, zero_dotProduct]
  have hnonneg : 0 ≤ u ⬝ᵥ b := by
    simpa [hzero] using hle
  exact (not_lt_of_ge hnonneg) hu.negative_rhs

end OrderedRing

section OrderedField

variable [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- An infeasible zero-dimensional system has a negative right-hand side entry. -/
lemma exists_negative_rhs_of_infeasible_zero_dim
    {m : ℕ} (A : Matrix (Fin m) (Fin 0) 𝕜) (b : Fin m → 𝕜)
    (h_infeasible : ¬ ∃ x : Fin 0 → 𝕜, A *ᵥ x ≤ b) :
    ∃ i : Fin m, b i < 0 := by
  classical
  -- If every right-hand side were nonnegative, the unique `Fin 0` vector would be feasible.
  by_contra hneg
  have hb_nonneg : 0 ≤ b := by
    intro i
    by_contra hbi
    exact hneg ⟨i, lt_of_not_ge hbi⟩
  apply h_infeasible
  refine ⟨Fin.elim0, ?_⟩
  simpa using hb_nonneg

/-- A negative right-hand side entry yields a single-support Farkas certificate. -/
lemma single_support_farkas_certificate_of_negative_rhs
    {m : ℕ} (A : Matrix (Fin m) (Fin 0) 𝕜) (b : Fin m → 𝕜) {i : Fin m}
    (hi : b i < 0) :
    IsFarkasCertificate A b (Pi.single i 1) := by
  refine
    { nonneg := ?_
      annihilates := ?_
      negative_rhs := ?_ }
  · -- The single-support multiplier is nonnegative coordinatewise.
    intro j
    by_cases hji : j = i
    · subst hji
      simp
    · simp [hji]
  · -- There are no columns in dimension zero, so annihilation is automatic.
    ext j
    exact Fin.elim0 j
  · -- Evaluating the single-support multiplier picks out the negative right-hand side.
    rw [single_dotProduct, one_mul]
    exact hi

/-- A certificate for a Fourier-Motzkin step lifts to the original system. -/
lemma lift_farkas_certificate_from_fourier_step
    {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) 𝕜) (b : Fin m → 𝕜)
    {v : FourierStepIndex A → 𝕜}
    (hv : IsFarkasCertificate (fourier_step_matrix A) (fourier_step_rhs A b) v) :
    ∃ u : Fin m → 𝕜, IsFarkasCertificate A b u := by
  let u : Fin m → 𝕜 := ∑ s, v s • fourier_step_row_multiplier A s
  refine ⟨u, ?_⟩
  refine
    { nonneg := ?_
      annihilates := ?_
      negative_rhs := ?_ }
  · -- Each step-row multiplier is nonnegative, so their `v`-weighted sum stays nonnegative.
    intro i
    simpa [u, Fintype.sum_sum_type] using
      add_nonneg
        (Finset.sum_nonneg
          (fun s _ ↦
            mul_nonneg (hv.nonneg (Sum.inl s))
              ((fourier_step_row_multiplier_nonneg A (Sum.inl s)) i)))
        (Finset.sum_nonneg
          (fun s _ ↦
            mul_nonneg (hv.nonneg (Sum.inr s))
              ((fourier_step_row_multiplier_nonneg A (Sum.inr s)) i)))
  · -- The summed multiplier annihilates `A` because each step row reproduces a row of the
    -- eliminated system with zero last coordinate.
    have hu_vecMul :
        u ᵥ* A =
          ∑ s, v s •
            ((Fin.lastCases (0 : 𝕜) (fourier_step_matrix A s) : Fin (n + 1) → 𝕜)) := by
      calc
        u ᵥ* A = ∑ s, (v s • fourier_step_row_multiplier A s) ᵥ* A := by
          dsimp [u]
          rw [Matrix.sum_vecMul]
        _ = ∑ s, v s • (fourier_step_row_multiplier A s ᵥ* A) := by
          congr with s
          rw [Matrix.smul_vecMul]
        _ = ∑ s, v s •
            ((Fin.lastCases (0 : 𝕜) (fourier_step_matrix A s) : Fin (n + 1) → 𝕜)) := by
          congr with s
          rw [fourier_step_row_multiplier_vecMul]
    ext j
    rw [hu_vecMul]
    refine Fin.lastCases ?_ ?_ j
    · simp
    · intro j'
      have hcoord :
          (∑ s, v s •
              ((Fin.lastCases (0 : 𝕜) (fourier_step_matrix A s) : Fin (n + 1) → 𝕜)))
              (Fin.castSucc j') =
            (v ᵥ* fourier_step_matrix A) j' := by
        simp [Matrix.vecMul, dotProduct, Fin.lastCases_castSucc]
      exact hcoord.trans <| by simpa using congrFun hv.annihilates j'
  · -- The weighted right-hand side is preserved by the canonical step-row multipliers.
    have hu_rhs : u ⬝ᵥ b = v ⬝ᵥ fourier_step_rhs A b := by
      calc
        u ⬝ᵥ b = ∑ s, (v s • fourier_step_row_multiplier A s) ⬝ᵥ b := by
          dsimp [u]
          rw [sum_dotProduct]
        _ = ∑ s, v s • (fourier_step_row_multiplier A s ⬝ᵥ b) := by
          congr with s
          rw [smul_dotProduct]
        _ = ∑ s, v s • fourier_step_rhs A b s := by
          congr with s
          rw [fourier_step_row_multiplier_dot_rhs]
        _ = v ⬝ᵥ fourier_step_rhs A b := by
          rfl
    rw [hu_rhs]
    exact hv.negative_rhs

/-- Every infeasible finite system of linear inequalities admits a Farkas certificate. -/
lemma exists_farkas_certificate_of_infeasible_fin
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (h_infeasible : ¬ ∃ x : Fin n → 𝕜, A *ᵥ x ≤ b) :
    ∃ u : Fin m → 𝕜, IsFarkasCertificate A b u := by
  induction n generalizing m b with
  | zero =>
      -- In dimension zero, infeasibility means that some residual inequality is `0 ≤ b i < 0`.
      rcases exists_negative_rhs_of_infeasible_zero_dim A b h_infeasible with ⟨i, hi⟩
      exact ⟨Pi.single i 1, single_support_farkas_certificate_of_negative_rhs A b hi⟩
  | succ n ih =>
      classical
      -- Any feasible point for the step system would extend to a feasible point for the original
      -- system, contradicting the induction hypothesis.
      have h_step_infeasible :
          ¬ ∃ x : Fin n → 𝕜, fourier_step_matrix A *ᵥ x ≤ fourier_step_rhs A b := by
        intro hx
        rcases hx with ⟨x, hx⟩
        rcases (fourier_motzkin_step_iff_exists_last_coordinate A b x).1 hx with ⟨x_last, hx_last⟩
        exact h_infeasible ⟨Fin.snoc x x_last, hx_last⟩
      let e : FourierStepIndex A ≃ Fin (Fintype.card (FourierStepIndex A)) :=
        Fintype.equivFin (FourierStepIndex A)
      let A' : Matrix (Fin (Fintype.card (FourierStepIndex A))) (Fin n) 𝕜 :=
        (fourier_step_matrix A).reindex e (Equiv.refl _)
      let b' : Fin (Fintype.card (FourierStepIndex A)) → 𝕜 := fourier_step_rhs A b ∘ e.symm
      have h_reindex_solution :
          (∃ x : Fin n → 𝕜, A' *ᵥ x ≤ b') ↔
            ∃ x : Fin n → 𝕜, fourier_step_matrix A *ᵥ x ≤ fourier_step_rhs A b := by
        simpa [A', b', e] using
          exists_solution_reindex_iff e (Equiv.refl (Fin n))
            (fourier_step_matrix A) (fourier_step_rhs A b)
      have h_reindex_certificate :
          (∃ u : Fin (Fintype.card (FourierStepIndex A)) → 𝕜, IsFarkasCertificate A' b' u) ↔
            ∃ u : FourierStepIndex A → 𝕜,
              IsFarkasCertificate (fourier_step_matrix A) (fourier_step_rhs A b) u := by
        simpa [A', b', e] using
          exists_isFarkasCertificate_reindex_iff e (Equiv.refl (Fin n))
            (fourier_step_matrix A) (fourier_step_rhs A b)
      have hA'_infeasible : ¬ ∃ x : Fin n → 𝕜, A' *ᵥ x ≤ b' := by
        intro hx
        exact h_step_infeasible (h_reindex_solution.mp hx)
      rcases ih A' b' hA'_infeasible with ⟨u', hu'⟩
      rcases h_reindex_certificate.mp ⟨u', hu'⟩ with ⟨v, hv⟩
      exact lift_farkas_certificate_from_fourier_step A b hv

/-- The finite-index Fourier-Motzkin induction proves Farkas’ lemma. -/
theorem farkas_lemma_linear_inequalities_fin
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜) :
    (¬ ∃ x : Fin n → 𝕜, A *ᵥ x ≤ b) ↔
      ∃ u : Fin m → 𝕜, IsFarkasCertificate A b u := by
  constructor
  · -- The hard direction is the inductive Fourier-Motzkin construction of a certificate.
    intro h_infeasible
    exact exists_farkas_certificate_of_infeasible_fin A b h_infeasible
  · -- The easy direction is the standard weighted-inequality contradiction.
    rintro ⟨u, hu⟩
    exact farkas_certificate_excludes_solution hu

/-- Farkas’ lemma for linear inequalities. A finite system of linear inequalities `A *ᵥ x ≤ b` is
infeasible if and only if there is a nonnegative multiplier vector `u` such that `u ᵥ* A = 0`
and `u ⬝ᵥ b < 0`. -/
theorem farkas_lemma_linear_inequalities
    {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n 𝕜) (b : m → 𝕜) :
    (¬ ∃ x : n → 𝕜, A *ᵥ x ≤ b) ↔ ∃ u : m → 𝕜, IsFarkasCertificate A b u := by
  classical
  let em : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
  let en : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let A' : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card n)) 𝕜 := A.reindex em en
  let b' : Fin (Fintype.card m) → 𝕜 := b ∘ em.symm
  have hfeasible :
      (∃ x : Fin (Fintype.card n) → 𝕜, A' *ᵥ x ≤ b') ↔ ∃ x : n → 𝕜, A *ᵥ x ≤ b := by
    simpa [A', b', em, en] using exists_solution_reindex_iff em en A b
  have hcertificate :
      (∃ u : Fin (Fintype.card m) → 𝕜, IsFarkasCertificate A' b' u) ↔
        ∃ u : m → 𝕜, IsFarkasCertificate A b u := by
    simpa [A', b', em, en] using exists_isFarkasCertificate_reindex_iff em en A b
  exact
    (not_congr hfeasible).symm.trans <|
      (farkas_lemma_linear_inequalities_fin A' b').trans hcertificate

namespace Matrix

/-- A finite system `B *ᵥ z ≤ d` over a linearly ordered field is feasible exactly when
each nonnegative row multiplier annihilating `B` evaluates nonnegatively on `d`. -/
theorem exists_mulVec_le_iff_forall_multiplier_nonneg
    {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n 𝕜) (d : m → 𝕜) :
    (∃ z : n → 𝕜, B *ᵥ z ≤ d) ↔
      ∀ u : m → 𝕜, 0 ≤ u → u ᵥ* B = 0 → 0 ≤ u ⬝ᵥ d := by
  constructor
  · intro hfeasible u hu huB
    by_contra hneg
    exact (farkas_lemma_linear_inequalities B d).mpr
      ⟨u, ⟨hu, huB, lt_of_not_ge hneg⟩⟩ hfeasible
  · intro hnonneg
    by_contra hinfeasible
    obtain ⟨u, hu⟩ := (farkas_lemma_linear_inequalities B d).mp hinfeasible
    exact (not_lt_of_ge (hnonneg u hu.nonneg hu.annihilates)) hu.negative_rhs

end Matrix

/-- Over a linearly ordered field, the finite system `A *ᵥ x = b` has a componentwise
nonnegative solution if and only if `u ⬝ᵥ b ≤ 0` for every row multiplier `u` satisfying
`u ᵥ* A ≤ 0`. -/
theorem feasible_nonnegative_linear_system_iff_nonpositive_row_multipliers
    {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n 𝕜) (b : m → 𝕜) :
    (∃ x : n → 𝕜, A *ᵥ x = b ∧ 0 ≤ x) ↔
      ∀ u : m → 𝕜, u ᵥ* A ≤ 0 → u ⬝ᵥ b ≤ 0 := by
  constructor
  · rintro ⟨x, rfl, hx_nonneg⟩ u huA
    calc
      u ⬝ᵥ (A *ᵥ x) = (u ᵥ* A) ⬝ᵥ x := by rw [Matrix.dotProduct_mulVec]
      _ ≤ 0 := by
        simpa [dotProduct] using
          Finset.sum_nonpos fun j _ ↦ by
            have hneg : 0 ≤ -((u ᵥ* A) j) := neg_nonneg.mpr (huA j)
            have hmul : 0 ≤ -((u ᵥ* A) j) * x j := mul_nonneg hneg (hx_nonneg j)
            nlinarith
  · intro h_multiplier
    by_contra h_feasible
    classical
    let M : Matrix ((m ⊕ m) ⊕ n) n 𝕜 :=
      Matrix.fromRows (Matrix.fromRows A (-A)) (-(1 : Matrix n n 𝕜))
    let c : ((m ⊕ m) ⊕ n) → 𝕜 :=
      Sum.elim (Sum.elim b (-b)) 0
    have h_system :
        (∃ x : n → 𝕜, M *ᵥ x ≤ c) ↔ ∃ x : n → 𝕜, A *ᵥ x = b ∧ 0 ≤ x := by
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨x, le_antisymm ?_ ?_, ?_⟩
        · intro i
          simpa [M, c, Matrix.fromRows_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec] using
            hx (Sum.inl (Sum.inl i))
        · intro i
          have hi :
              (-(A *ᵥ x)) i ≤ (-b) i := by
            simpa [M, c, Matrix.fromRows_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec] using
              hx (Sum.inl (Sum.inr i))
          simpa using (neg_le_neg_iff.mp hi)
        · intro i
          have hi : (-x) i ≤ (0 : n → 𝕜) i := by
            simpa [M, c, Matrix.fromRows_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec] using
              hx (Sum.inr i)
          simpa using (neg_nonpos.mp hi)
      · rintro ⟨x, hx_eq, hx_nonneg⟩
        refine ⟨x, ?_⟩
        intro s
        rcases s with (i | i) | j
        · simp [M, c, Matrix.fromRows_mulVec, Matrix.neg_mulVec, congrFun hx_eq i]
        · simp [M, c, Matrix.fromRows_mulVec, Matrix.neg_mulVec, congrFun hx_eq i]
        · simpa [M, c, Matrix.fromRows_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec] using
            neg_nonpos.mpr (hx_nonneg j)
    have h_infeasible : ¬ ∃ x : n → 𝕜, M *ᵥ x ≤ c := by
      exact fun hx ↦ h_feasible (h_system.mp hx)
    obtain ⟨v, hv⟩ := (farkas_lemma_linear_inequalities M c).mp h_infeasible
    let v₁ : m → 𝕜 := fun i ↦ v (Sum.inl (Sum.inl i))
    let v₂ : m → 𝕜 := fun i ↦ v (Sum.inl (Sum.inr i))
    let w : m → 𝕜 := v₂ - v₁
    have hw_eq :
        w ᵥ* A = -(fun j ↦ v (Sum.inr j)) := by
      ext j
      have h_ann :
          v₁ ᵥ* A + v₂ ᵥ* (-A) + (fun k ↦ v (Sum.inr k)) ᵥ* (-(1 : Matrix n n 𝕜)) = 0 :=
        by
          simpa [M, v₁, v₂, Matrix.vecMul_fromRows, Function.comp_def] using hv.annihilates
      have hj : (v₁ ᵥ* A) j - (v₂ ᵥ* A) j - v (Sum.inr j) = 0 := by
        simpa [Matrix.vecMul_neg, Matrix.vecMul_one, sub_eq_add_neg] using congrFun h_ann j
      have hwj : (w ᵥ* A) j = (v₂ ᵥ* A) j - (v₁ ᵥ* A) j := by
        simpa [w] using congrFun (Matrix.sub_vecMul A v₂ v₁) j
      have hj' : (v₂ ᵥ* A) j - (v₁ ᵥ* A) j = -v (Sum.inr j) := by
        linarith
      exact hwj.trans hj'
    have hw_nonpos : w ᵥ* A ≤ 0 := by
      intro j
      have hj_nonneg : 0 ≤ v (Sum.inr j) := hv.nonneg (Sum.inr j)
      have hj_eq : (w ᵥ* A) j = -v (Sum.inr j) := congrFun hw_eq j
      rw [hj_eq]
      exact neg_nonpos.mpr hj_nonneg
    have hw_pos : 0 < w ⬝ᵥ b := by
      have hv_rhs :
          v ⬝ᵥ c = v₁ ⬝ᵥ b - v₂ ⬝ᵥ b := by
        have hv_split :
            v = Sum.elim (Sum.elim v₁ v₂) (fun j ↦ v (Sum.inr j)) := by
          funext s
          rcases s with (i | i) | j <;> rfl
        calc
          v ⬝ᵥ c = v ⬝ᵥ Sum.elim (Sum.elim b (-b)) 0 := by rfl
          _ = (Sum.elim v₁ v₂) ⬝ᵥ Sum.elim b (-b) + (fun j ↦ v (Sum.inr j)) ⬝ᵥ 0 := by
            rw [hv_split, sumElim_dotProduct_sumElim]
            simp
          _ = (Sum.elim v₁ v₂) ⬝ᵥ Sum.elim b (-b) := by simp
          _ = v₁ ⬝ᵥ b + v₂ ⬝ᵥ (-b) := by rw [sumElim_dotProduct_sumElim]
          _ = v₁ ⬝ᵥ b - v₂ ⬝ᵥ b := by simp [sub_eq_add_neg]
      have hw_dot : w ⬝ᵥ b = v₂ ⬝ᵥ b - v₁ ⬝ᵥ b := by
        simp [w, sub_dotProduct]
      linarith [hv.negative_rhs, hv_rhs, hw_dot]
    exact not_lt_of_ge (h_multiplier w hw_nonpos) hw_pos

/-- a coordinatewise strict solution of `A *ᵥ x` can be rescaled to
satisfy `A *ᵥ y ≤ -1` coordinatewise. -/
lemma exists_mulVec_le_neg_one_of_lt_zero
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) 𝕜} :
    (∃ x : Fin n → 𝕜, ∀ i : Fin m, (A *ᵥ x) i < 0) →
      ∃ y : Fin n → 𝕜, A *ᵥ y ≤ (-1 : Fin m → 𝕜) := by
  rintro ⟨x, hx⟩
  let t : 𝕜 := ∑ i, 1 / (-(A *ᵥ x) i)
  refine ⟨t • x, ?_⟩
  intro i
  -- Each reciprocal term is dominated by the sum `t`.
  have hterm_le : 1 / (-(A *ᵥ x) i) ≤ t := by
    dsimp [t]
    exact Finset.single_le_sum
      (fun j _ ↦ one_div_nonneg.mpr <| neg_nonneg.mpr <| le_of_lt <| hx j)
      (Finset.mem_univ i)
  -- The strict negativity hypothesis makes the denominator positive.
  have hdenom_pos : 0 < -(A *ᵥ x) i := by
    linarith [hx i]
  have hmul :
      (1 / (-(A *ᵥ x) i)) * (-(A *ᵥ x) i) ≤ t * (-(A *ᵥ x) i) :=
    mul_le_mul_of_nonneg_right hterm_le hdenom_pos.le
  have hone : (1 / (-(A *ᵥ x) i)) * (-(A *ᵥ x) i) = 1 := by
    rw [one_div, inv_mul_cancel₀ hdenom_pos.ne']
  have hge : 1 ≤ t * (-(A *ᵥ x) i) := by
    rw [hone] at hmul
    exact hmul
  have hbound : t * (A *ᵥ x) i ≤ -1 := by
    nlinarith
  -- Rewriting the scaled matrix-vector product finishes the coordinatewise bound.
  calc
    (A *ᵥ (t • x)) i = t * (A *ᵥ x) i := by
      rw [Matrix.mulVec_smul]
      simp
    _ ≤ -1 := hbound

/-- a Farkas certificate for right-hand side `-1` has positive mass on
the constant-one vector. -/
lemma farkas_neg_one_dot_one_pos
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) 𝕜} {u : Fin m → 𝕜} :
    IsFarkasCertificate A (-1 : Fin m → 𝕜) u → 0 < u ⬝ᵥ (1 : Fin m → 𝕜) := by
  intro hcert
  -- Rewriting against the constant `-1` vector reduces the claim to the certificate inequality.
  have hdot : u ⬝ᵥ (-1 : Fin m → 𝕜) = -(u ⬝ᵥ (1 : Fin m → 𝕜)) := by
    simp
  nlinarith [hcert.negative_rhs, hdot]

/-- a Farkas certificate for right-hand side `-1` normalizes to a
solution of the normalized nonnegative left-kernel system. -/
lemma exists_farkas_neg_one_iff_normalized
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) 𝕜} :
    (∃ u : Fin m → 𝕜, IsFarkasCertificate A (-1 : Fin m → 𝕜) u) ↔
      ∃ u : Fin m → 𝕜, u ᵥ* A = 0 ∧ 0 ≤ u ∧ u ⬝ᵥ (1 : Fin m → 𝕜) = 1 := by
  constructor
  · rintro ⟨u, hcert⟩
    let v : Fin m → 𝕜 := (u ⬝ᵥ (1 : Fin m → 𝕜))⁻¹ • u
    have hpos : 0 < u ⬝ᵥ (1 : Fin m → 𝕜) :=
      farkas_neg_one_dot_one_pos hcert
    have hkernel : v ᵥ* A = 0 := by
      -- Scaling preserves the left-kernel equation.
      dsimp [v]
      rw [Matrix.smul_vecMul, hcert.annihilates, smul_zero]
    have hnonneg : 0 ≤ v := by
      -- The normalization factor is nonnegative, so nonnegativity is preserved pointwise.
      intro i
      dsimp [v]
      exact smul_nonneg (inv_nonneg.mpr hpos.le) (hcert.nonneg i)
    have hnorm : v ⬝ᵥ (1 : Fin m → 𝕜) = 1 := by
      -- The normalization factor is chosen so that the dot product with `1` becomes exactly `1`.
      dsimp [v]
      rw [smul_dotProduct]
      simpa [smul_eq_mul] using inv_mul_cancel₀ hpos.ne'
    exact ⟨v, hkernel, hnonneg, hnorm⟩
  · rintro ⟨u, hkernel, hnonneg, hnorm⟩
    refine ⟨u, ⟨hnonneg, hkernel, ?_⟩⟩
    -- The normalization equation turns the dot product against `-1` into `-1`.
    have hdot : u ⬝ᵥ (-1 : Fin m → 𝕜) = -(u ⬝ᵥ (1 : Fin m → 𝕜)) := by
      simp
    rw [hdot, hnorm]
    norm_num

/-- the coordinatewise strict system `A *ᵥ x < 0` is feasible exactly
when the scaled system `A *ᵥ y ≤ -1` is feasible. -/
lemma exists_mulVec_lt_zero_iff_le_neg_one
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) 𝕜} :
    (∃ x : Fin n → 𝕜, ∀ i : Fin m, (A *ᵥ x) i < 0) ↔
      ∃ y : Fin n → 𝕜, A *ᵥ y ≤ (-1 : Fin m → 𝕜) := by
  constructor
  · exact exists_mulVec_le_neg_one_of_lt_zero
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    intro i
    exact lt_of_le_of_lt (hy i) (by norm_num)

/-- For an `m × n` matrix `A`, the coordinatewise strict system
`∀ i, (A *ᵥ x) i < 0` is feasible if and only if the normalized nonnegative left-kernel system
`u ᵥ* A = 0`, `0 ≤ u`, and `u ⬝ᵥ (1 : Fin m → 𝕜) = 1` is infeasible. -/
theorem strict_feasible_iff_no_normalized_farkas
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) :
    (∃ x : Fin n → 𝕜, ∀ i : Fin m, (A *ᵥ x) i < 0) ↔
      ¬ ∃ u : Fin m → 𝕜, u ᵥ* A = 0 ∧ 0 ≤ u ∧ u ⬝ᵥ (1 : Fin m → 𝕜) = 1 := by
  classical
  have hstrict :
      (∃ x : Fin n → 𝕜, ∀ i : Fin m, (A *ᵥ x) i < 0) ↔
        ¬ ∃ u : Fin m → 𝕜, IsFarkasCertificate A (-1 : Fin m → 𝕜) u := by
    rw [exists_mulVec_lt_zero_iff_le_neg_one]
    constructor
    · intro hy hcert
      exact (farkas_lemma_linear_inequalities A (-1 : Fin m → 𝕜)).mpr hcert hy
    · intro hcert
      by_contra hy
      exact hcert ((farkas_lemma_linear_inequalities A (-1 : Fin m → 𝕜)).mp hy)
  have hnormalized :
      (¬ ∃ u : Fin m → 𝕜, IsFarkasCertificate A (-1 : Fin m → 𝕜) u) ↔
        ¬ ∃ u : Fin m → 𝕜, u ᵥ* A = 0 ∧ 0 ≤ u ∧ u ⬝ᵥ (1 : Fin m → 𝕜) = 1 :=
    not_congr exists_farkas_neg_one_iff_normalized
  exact hstrict.trans hnormalized


/-- Feasibility of the finite mixed system `A *ᵥ x + B *ᵥ y ≤ f`,
`C *ᵥ x + D *ᵥ y = g`, and `0 ≤ x` is equivalent to
`u ⬝ᵥ f + v ⬝ᵥ g ≥ 0` for every pair `(u, v)` satisfying
`0 ≤ u`, `0 ≤ u ᵥ* A + v ᵥ* C`, and `u ᵥ* B + v ᵥ* D = 0`. -/
theorem mixed_linear_system_feasible_iff_nonnegative_multiplier_evaluation
    {m p n q : Type*} [Fintype m] [Fintype p] [Fintype n] [Fintype q]
    (A : Matrix m n 𝕜)
    (B : Matrix m p 𝕜)
    (C : Matrix q n 𝕜)
    (D : Matrix q p 𝕜)
    (f : m → 𝕜)
    (g : q → 𝕜) :
    (∃ x : n → 𝕜, ∃ y : p → 𝕜,
      0 ≤ x ∧ A *ᵥ x + B *ᵥ y ≤ f ∧ C *ᵥ x + D *ᵥ y = g) ↔
      ∀ u : m → 𝕜, ∀ v : q → 𝕜,
        0 ≤ u →
          0 ≤ u ᵥ* A + v ᵥ* C →
            u ᵥ* B + v ᵥ* D = 0 →
              0 ≤ u ⬝ᵥ f + v ⬝ᵥ g := by
  classical
  let M₁ : Matrix (m ⊕ q) (n ⊕ p) 𝕜 := Matrix.fromBlocks A B C D
  let M₂ : Matrix (q ⊕ n) (n ⊕ p) 𝕜 := Matrix.fromBlocks (-C) (-D) (-(1 : Matrix n n 𝕜)) 0
  let M : Matrix ((m ⊕ q) ⊕ (q ⊕ n)) (n ⊕ p) 𝕜 := Matrix.fromRows M₁ M₂
  let c : ((m ⊕ q) ⊕ (q ⊕ n)) → 𝕜 :=
    Sum.elim (Sum.elim f g) (Sum.elim (-g) 0)
  have h_feasible :
      (∃ z : n ⊕ p → 𝕜, M *ᵥ z ≤ c) ↔
        ∃ x : n → 𝕜, ∃ y : p → 𝕜,
          0 ≤ x ∧ A *ᵥ x + B *ᵥ y ≤ f ∧ C *ᵥ x + D *ᵥ y = g := by
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z ∘ Sum.inl, z ∘ Sum.inr, ?_, ?_, ?_⟩
      · intro i
        have hi : (M₂ *ᵥ z) (Sum.inr i) ≤ 0 := by
          simpa [M, c] using hz (Sum.inr (Sum.inr i))
        have hi' : -((z ∘ Sum.inl) i) ≤ 0 := by
          simpa [M₂, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec] using hi
        exact neg_nonpos.mp hi'
      · intro i
        have hi : (M₁ *ᵥ z) (Sum.inl i) ≤ f i := by
          simpa [M, c] using hz (Sum.inl (Sum.inl i))
        simpa [M₁, Matrix.fromBlocks_mulVec] using hi
      · apply le_antisymm
        · intro i
          have hi : (M₁ *ᵥ z) (Sum.inr i) ≤ g i := by
            simpa [M, c] using hz (Sum.inl (Sum.inr i))
          simpa [M₁, Matrix.fromBlocks_mulVec] using hi
        · intro i
          have hi : (M₂ *ᵥ z) (Sum.inl i) ≤ -g i := by
            simpa [M, c] using hz (Sum.inr (Sum.inl i))
          have hi' :
              -((C *ᵥ (z ∘ Sum.inl)) i) + -((D *ᵥ (z ∘ Sum.inr)) i) ≤ -g i := by
            simpa [M₂, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, add_assoc, add_left_comm,
              add_comm] using hi
          have hi'' : -((C *ᵥ (z ∘ Sum.inl) + D *ᵥ (z ∘ Sum.inr)) i) ≤ -g i := by
            simpa [Pi.add_apply, add_comm] using hi'
          simpa [add_comm] using neg_le_neg_iff.mp hi''
    · rintro ⟨x, y, hx, hxy, hEq⟩
      refine ⟨Sum.elim x y, ?_⟩
      intro s
      rcases s with (i | i) | (i | i)
      · have hi : (A *ᵥ x + B *ᵥ y) i ≤ f i := hxy i
        simpa [M, c, M₁, Matrix.fromBlocks_mulVec] using hi
      · have hi : (C *ᵥ x + D *ᵥ y) i ≤ g i := le_of_eq (congrFun hEq i)
        simpa [M, c, M₁, Matrix.fromBlocks_mulVec] using hi
      · have hi : -((C *ᵥ x + D *ᵥ y) i) ≤ -g i := by
          rw [congrFun hEq i]
        simpa [M, c, M₂, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, add_assoc, add_left_comm,
          add_comm, Pi.add_apply] using hi
      · have hi : -(x i) ≤ 0 := neg_nonpos.mpr (hx i)
        simpa [M, c, M₂, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec] using hi
  have h_certificate :
      (∃ w : ((m ⊕ q) ⊕ (q ⊕ n)) → 𝕜, IsFarkasCertificate M c w) ↔
        ∃ u : m → 𝕜, ∃ v : q → 𝕜,
          0 ≤ u ∧ 0 ≤ u ᵥ* A + v ᵥ* C ∧ u ᵥ* B + v ᵥ* D = 0 ∧ u ⬝ᵥ f + v ⬝ᵥ g < 0 := by
    constructor
    · rintro ⟨w, hw⟩
      let u : m → 𝕜 := (w ∘ Sum.inl) ∘ Sum.inl
      let v₁ : q → 𝕜 := (w ∘ Sum.inl) ∘ Sum.inr
      let v₂ : q → 𝕜 := (w ∘ Sum.inr) ∘ Sum.inl
      let s : n → 𝕜 := (w ∘ Sum.inr) ∘ Sum.inr
      let v : q → 𝕜 := v₁ - v₂
      have h_ann :
          (w ∘ Sum.inl) ᵥ* M₁ + (w ∘ Sum.inr) ᵥ* M₂ = 0 := by
        simpa [M, Matrix.vecMul_fromRows] using hw.annihilates
      have hs :
          u ᵥ* A + v ᵥ* C = s := by
        ext j
        have hj :
            (u ᵥ* A) j + (v₁ ᵥ* C) j + (-((v₂ ᵥ* C) j) + -(s j)) = 0 := by
          simpa [Function.comp, M₁, M₂, u, v₁, v₂, s, Matrix.vecMul_fromBlocks, Matrix.vecMul_neg,
            Matrix.vecMul_one] using congrFun h_ann (Sum.inl j)
        have hvCj : (v ᵥ* C) j = (v₁ ᵥ* C) j - (v₂ ᵥ* C) j := by
          simpa [v] using congrFun (Matrix.sub_vecMul C v₁ v₂) j
        have hEq : (u ᵥ* A) j + ((v₁ ᵥ* C) j - (v₂ ᵥ* C) j) = s j := by
          linarith
        simpa [Pi.add_apply, hvCj] using hEq
      have huvd :
          u ᵥ* B + v ᵥ* D = 0 := by
        ext j
        have hj : (u ᵥ* B) j + ((v₁ ᵥ* D) j + -((v₂ ᵥ* D) j)) = 0 := by
          simpa [M₁, M₂, u, v₁, v₂, s, Matrix.vecMul_fromBlocks, Matrix.vecMul_neg,
            add_assoc, add_left_comm, add_comm] using congrFun h_ann (Sum.inr j)
        have hvDj : (v ᵥ* D) j = (v₁ ᵥ* D) j - (v₂ ᵥ* D) j := by
          simpa [v] using congrFun (Matrix.sub_vecMul D v₁ v₂) j
        have hEq : (u ᵥ* B) j + ((v₁ ᵥ* D) j - (v₂ ᵥ* D) j) = 0 := by
          linarith
        simpa [Pi.add_apply, hvDj] using hEq
      have h_rhs : w ⬝ᵥ c = u ⬝ᵥ f + v ⬝ᵥ g := by
        have hw_split :
            w = Sum.elim (Sum.elim u v₁) (Sum.elim v₂ s) := by
          funext t
          rcases t with (i | i) | (i | i) <;> rfl
        calc
          w ⬝ᵥ c
              = Sum.elim (Sum.elim u v₁) (Sum.elim v₂ s) ⬝ᵥ
                  Sum.elim (Sum.elim f g) (Sum.elim (-g) 0) := by
                    rw [hw_split]
          _ = (Sum.elim u v₁) ⬝ᵥ Sum.elim f g + (Sum.elim v₂ s) ⬝ᵥ Sum.elim (-g) 0 := by
                rw [sumElim_dotProduct_sumElim]
          _ = (u ⬝ᵥ f + v₁ ⬝ᵥ g) + (v₂ ⬝ᵥ (-g) + s ⬝ᵥ 0) := by
                rw [sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim]
          _ = u ⬝ᵥ f + v ⬝ᵥ g := by
                simp [v, sub_eq_add_neg, add_assoc, add_comm]
      refine ⟨u, v, ?_, ?_, huvd, ?_⟩
      · intro i
        exact hw.nonneg (Sum.inl (Sum.inl i))
      · intro j
        rw [congrFun hs j]
        exact hw.nonneg (Sum.inr (Sum.inr j))
      · simpa [h_rhs] using hw.negative_rhs
    · rintro ⟨u, v, hu, huvC, huvd, hneg⟩
      let v₁ : q → 𝕜 := fun i ↦ max (v i) 0
      let v₂ : q → 𝕜 := fun i ↦ max (-v i) 0
      let s : n → 𝕜 := u ᵥ* A + v ᵥ* C
      let w : ((m ⊕ q) ⊕ (q ⊕ n)) → 𝕜 := Sum.elim (Sum.elim u v₁) (Sum.elim v₂ s)
      have hv : v₁ - v₂ = v := by
        funext i
        simp [v₁, v₂]
      refine ⟨w, ?_⟩
      refine
        { nonneg := ?_
          annihilates := ?_
          negative_rhs := ?_ }
      · intro t
        rcases t with (i | i) | (i | i)
        · exact hu i
        · exact le_max_right _ _
        · exact le_max_right _ _
        · exact huvC i
      · have h_ann :
            (w ∘ Sum.inl) ᵥ* M₁ + (w ∘ Sum.inr) ᵥ* M₂ = 0 := by
          ext j
          rcases j with j | j
          · have hvCj : (v ᵥ* C) j = (v₁ ᵥ* C) j - (v₂ ᵥ* C) j := by
              rw [← hv]
              simpa using congrFun (Matrix.sub_vecMul C v₁ v₂) j
            have hsj : (u ᵥ* A) j + (v₁ ᵥ* C) j - (v₂ ᵥ* C) j = s j := by
              have hsju : (u ᵥ* A + v ᵥ* C) j = s j := by
                simp [s]
              simpa [Pi.add_apply, hvCj, sub_eq_add_neg, add_assoc] using hsju
            have hj : (u ᵥ* A) j + (v₁ ᵥ* C) j - (v₂ ᵥ* C) j - s j = 0 := by
              linarith
            simpa [M₁, M₂, w, s, Matrix.vecMul_fromBlocks, Matrix.vecMul_neg, Matrix.vecMul_one,
              sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hj
          · have hvDj : (v ᵥ* D) j = (v₁ ᵥ* D) j - (v₂ ᵥ* D) j := by
              rw [← hv]
              simpa using congrFun (Matrix.sub_vecMul D v₁ v₂) j
            have hBj : (u ᵥ* B) j + (v₁ ᵥ* D) j - (v₂ ᵥ* D) j = 0 := by
              have hBju : (u ᵥ* B + v ᵥ* D) j = 0 := by
                simpa using congrFun huvd j
              simpa [Pi.add_apply, hvDj, sub_eq_add_neg, add_assoc] using hBju
            have hj : (u ᵥ* B) j + (v₁ ᵥ* D) j - (v₂ ᵥ* D) j = 0 := by
              exact hBj
            simpa [M₁, M₂, w, Matrix.vecMul_fromBlocks, Matrix.vecMul_neg, sub_eq_add_neg,
              add_assoc, add_left_comm, add_comm] using hj
        simpa [M, Matrix.vecMul_fromRows] using h_ann
      · change
          Sum.elim (Sum.elim u v₁) (Sum.elim v₂ s) ⬝ᵥ
              Sum.elim (Sum.elim f g) (Sum.elim (-g) 0) < 0
        rw [sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim]
        have hneg' : u ⬝ᵥ f + (v₁ - v₂) ⬝ᵥ g < 0 := by
          rw [hv]
          exact hneg
        simpa [sub_dotProduct, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hneg'
  have h_multiplier :
      (¬ ∃ u : m → 𝕜, ∃ v : q → 𝕜,
        0 ≤ u ∧ 0 ≤ u ᵥ* A + v ᵥ* C ∧ u ᵥ* B + v ᵥ* D = 0 ∧ u ⬝ᵥ f + v ⬝ᵥ g < 0) ↔
        ∀ u : m → 𝕜, ∀ v : q → 𝕜,
          0 ≤ u →
            0 ≤ u ᵥ* A + v ᵥ* C →
              u ᵥ* B + v ᵥ* D = 0 →
                0 ≤ u ⬝ᵥ f + v ⬝ᵥ g := by
    constructor
    · intro h u v hu huvC huvd
      by_contra hneg
      exact h ⟨u, v, hu, huvC, huvd, lt_of_not_ge hneg⟩
    · intro h hneg
      rcases hneg with ⟨u, v, hu, huvC, huvd, hneg⟩
      exact not_lt_of_ge (h u v hu huvC huvd) hneg
  have h_farkas := farkas_lemma_linear_inequalities M c
  have h_no_certificate :
      (¬ ∃ w : ((m ⊕ q) ⊕ (q ⊕ n)) → 𝕜, IsFarkasCertificate M c w) ↔
        ∀ u : m → 𝕜, ∀ v : q → 𝕜,
          0 ≤ u →
            0 ≤ u ᵥ* A + v ᵥ* C →
              u ᵥ* B + v ᵥ* D = 0 →
                0 ≤ u ⬝ᵥ f + v ⬝ᵥ g :=
    (not_congr h_certificate).trans h_multiplier
  exact
    h_feasible.symm.trans <|
      ⟨(fun hz ↦ h_no_certificate.mp (fun hw ↦ (h_farkas.mpr hw) hz)),
        fun h ↦ by
          by_contra hz
          exact (h_no_certificate.mpr h) (h_farkas.mp hz)⟩

/-- On a nonempty finite system over a linearly ordered field, a linear inequality is valid
exactly when a nonnegative row multiplier represents its coefficients with right-hand side
at most its bound. -/
theorem valid_iff_exists_nonneg_row_multiplier
    {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜)
    (b : m → 𝕜)
    (c : n → 𝕜)
    (δ : 𝕜)
    (hP_nonempty : Set.Nonempty {x : n → 𝕜 | A *ᵥ x ≤ b}) :
    (∀ ⦃x : n → 𝕜⦄, x ∈ {x : n → 𝕜 | A *ᵥ x ≤ b} → c ⬝ᵥ x ≤ δ) ↔
      ∃ u : m → 𝕜, 0 ≤ u ∧ u ᵥ* A = c ∧ u ⬝ᵥ b ≤ δ := by
  let B : Matrix Unit m 𝕜 := Matrix.of (fun _ i ↦ b i)
  let M : Matrix (n ⊕ Unit) (m ⊕ Unit) 𝕜 :=
    Matrix.fromBlocks A.transpose 0 B (1 : Matrix Unit Unit 𝕜)
  let d : (n ⊕ Unit) → 𝕜 := Sum.elim c fun _ ↦ δ
  have htranspose_mulVec (u : m → 𝕜) : A.transpose *ᵥ u = u ᵥ* A := by
    simpa using (Matrix.vecMul_transpose A.transpose u).symm
  have hbottom_block_mulVec (u : m → 𝕜) :
      (B *ᵥ u) () = u ⬝ᵥ b := by
    change ∑ i, b i * u i = u ⬝ᵥ b
    simpa [dotProduct] using dotProduct_comm b u
  have hrow_eval (w : (n ⊕ Unit) → 𝕜) (i : m) :
      (w ᵥ* M) (Sum.inl i) = (A *ᵥ (w ∘ Sum.inl)) i + w (Sum.inr ()) * b i := by
    have htop : ((w ∘ Sum.inl) ᵥ* A.transpose) i = (A *ᵥ (w ∘ Sum.inl)) i := by
      simpa using congrFun (Matrix.vecMul_transpose A (w ∘ Sum.inl)) i
    calc
      (w ᵥ* M) (Sum.inl i)
          = ((w ∘ Sum.inl) ᵥ* A.transpose) i + ((w ∘ Sum.inr) ᵥ* B) i := by
              exact congrFun
                (Matrix.vecMul_fromBlocks A.transpose 0 B
                  (1 : Matrix Unit Unit 𝕜) w) (Sum.inl i)
      _ = (A *ᵥ (w ∘ Sum.inl)) i + ((w ∘ Sum.inr) ᵥ* B) i := by
            rw [htop]
      _ = (A *ᵥ (w ∘ Sum.inl)) i + w (Sum.inr ()) * b i := by
            simp [B, Matrix.vecMul, dotProduct]
  have hslack_eval (w : (n ⊕ Unit) → 𝕜) :
      (w ᵥ* M) (Sum.inr ()) = w (Sum.inr ()) := by
    unfold M
    rw [Matrix.vecMul_fromBlocks]
    simp only [Sum.elim_inr, Matrix.vecMul_zero, Matrix.vecMul_one, zero_add, Function.comp_apply]
  have hdual_eval (w : (n ⊕ Unit) → 𝕜) :
      w ⬝ᵥ d = c ⬝ᵥ (w ∘ Sum.inl) + w (Sum.inr ()) * δ := by
    have hw : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by
      funext s
      rcases s with j | _
      · rfl
      · rfl
    calc
      w ⬝ᵥ d = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) ⬝ᵥ Sum.elim c (fun _ ↦ δ) := by
        rw [hw]
        rfl
      _ = (w ∘ Sum.inl) ⬝ᵥ c + (w ∘ Sum.inr) ⬝ᵥ (fun _ ↦ δ) := by
        simpa using
          sumElim_dotProduct_sumElim (w ∘ Sum.inl) c ((w ∘ Sum.inr) : Unit → 𝕜)
            (fun _ : Unit ↦ δ)
      _ = c ⬝ᵥ (w ∘ Sum.inl) + w (Sum.inr ()) * δ := by
        simp [dotProduct_comm]
  have hfeasible :
      (∃ z : m ⊕ Unit → 𝕜, M *ᵥ z = d ∧ 0 ≤ z) ↔
        ∃ u : m → 𝕜, 0 ≤ u ∧ u ᵥ* A = c ∧ u ⬝ᵥ b ≤ δ := by
    constructor
    · rintro ⟨z, hz, hz_nonneg⟩
      let u : m → 𝕜 := z ∘ Sum.inl
      have hu_row : u ᵥ* A = c := by
        ext j
        have hj : (M *ᵥ z) (Sum.inl j) = d (Sum.inl j) :=
          congrFun hz (Sum.inl j)
        unfold M at hj
        rw [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, htranspose_mulVec] at hj
        exact hj
      have hu_eval_le : u ⬝ᵥ b ≤ δ := by
        have hbottom : (M *ᵥ z) (Sum.inr ()) = d (Sum.inr ()) :=
          congrFun hz (Sum.inr ())
        have hs_nonneg : 0 ≤ z (Sum.inr ()) := hz_nonneg (Sum.inr ())
        have hbottom' : u ⬝ᵥ b + z (Sum.inr ()) = δ := by
          unfold M at hbottom
          rw [Matrix.fromBlocks_mulVec, Matrix.one_mulVec] at hbottom
          change (B *ᵥ u) () + z (Sum.inr ()) = δ at hbottom
          rw [hbottom_block_mulVec] at hbottom
          exact hbottom
        linarith
      exact ⟨u, fun i ↦ hz_nonneg (Sum.inl i), hu_row, hu_eval_le⟩
    · rintro ⟨u, hu_nonneg, hu_row, hu_eval_le⟩
      let z : m ⊕ Unit → 𝕜 := Sum.elim u fun _ ↦ δ - u ⬝ᵥ b
      refine ⟨z, ?_, ?_⟩
      · unfold M
        rw [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, Matrix.one_mulVec]
        funext s
        rcases s with j | ⟨⟩
        · change (A.transpose *ᵥ u) j = c j
          rw [htranspose_mulVec]
          exact congrFun hu_row j
        · change (B *ᵥ u) () + (δ - u ⬝ᵥ b) = δ
          rw [hbottom_block_mulVec]
          ring
      · intro s
        rcases s with i | _
        · exact hu_nonneg i
        · exact sub_nonneg.mpr hu_eval_le
  have hdual :
      (∀ w : (n ⊕ Unit) → 𝕜, w ᵥ* M ≤ 0 → w ⬝ᵥ d ≤ 0) ↔
        ∀ ⦃x : n → 𝕜⦄, x ∈ {x : n → 𝕜 | A *ᵥ x ≤ b} → c ⬝ᵥ x ≤ δ := by
    constructor
    · intro h x hx
      let w : (n ⊕ Unit) → 𝕜 := Sum.elim x fun _ ↦ (-1 : 𝕜)
      have hw : w ᵥ* M ≤ 0 := by
        intro s
        rcases s with i | _
        · have hi : (A *ᵥ x) i + w (Sum.inr ()) * b i ≤ 0 := by
            simpa [w, sub_eq_add_neg] using sub_nonpos.mpr (hx i)
          simpa [hrow_eval, w] using hi
        · have hneg : (-1 : 𝕜) ≤ 0 := neg_nonpos.mpr zero_le_one
          simp [hslack_eval, w, hneg]
      have hwd : w ⬝ᵥ d ≤ 0 := h w hw
      have hsub : c ⬝ᵥ x - δ ≤ 0 := by
        simpa [hdual_eval, w, sub_eq_add_neg] using hwd
      exact sub_nonpos.mp hsub
    · intro hvalid' w hw
      let x : n → 𝕜 := w ∘ Sum.inl
      let α : 𝕜 := w (Sum.inr ())
      have hα_nonpos : α ≤ 0 := by
        simpa [α, hslack_eval] using hw (Sum.inr ())
      rcases lt_or_eq_of_le hα_nonpos with hα_neg | hα_zero
      · let t : 𝕜 := -α
        have ht_pos : 0 < t := by
          simpa [t] using neg_pos.mpr hα_neg
        let y : n → 𝕜 := t⁻¹ • x
        have hy : y ∈ {x : n → 𝕜 | A *ᵥ x ≤ b} := by
          intro i
          have hi : (A *ᵥ x) i + α * b i ≤ 0 := by
            simpa [x, α, hrow_eval] using hw (Sum.inl i)
          have hbound : (A *ᵥ x) i ≤ t * b i := by
            have hsub : (A *ᵥ x) i - t * b i ≤ 0 := by
              simpa [t, sub_eq_add_neg] using hi
            exact sub_nonpos.mp hsub
          calc
            (A *ᵥ y) i = t⁻¹ * (A *ᵥ x) i := by
              simp [y, Matrix.mulVec_smul]
            _ ≤ t⁻¹ * (t * b i) := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr ht_pos.le)
            _ = b i := by
              rw [← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul]
        have hy_valid : c ⬝ᵥ y ≤ δ := hvalid' hy
        have hx_eq : x = t • y := by
          ext j
          dsimp [y]
          calc
            x j = (t * t⁻¹) * x j := by rw [mul_inv_cancel₀ ht_pos.ne', one_mul]
            _ = t * (t⁻¹ * x j) := by ring
        have hwd_eq : w ⬝ᵥ d = t * (c ⬝ᵥ y - δ) := by
          calc
            w ⬝ᵥ d = c ⬝ᵥ x + α * δ := by
              simp [x, α, hdual_eval]
            _ = c ⬝ᵥ (t • y) - t * δ := by
              simp [hx_eq, t, α]
            _ = t * (c ⬝ᵥ y) - t * δ := by
              rw [dotProduct_smul, smul_eq_mul]
            _ = t * (c ⬝ᵥ y - δ) := by
              ring
        rw [hwd_eq]
        exact mul_nonpos_of_nonneg_of_nonpos ht_pos.le (sub_nonpos.mpr hy_valid)
      · have hdir : A *ᵥ x ≤ 0 := by
          intro i
          have hi : (A *ᵥ x) i + α * b i ≤ 0 := by
            simpa [x, α, hrow_eval] using hw (Sum.inl i)
          simpa [hα_zero] using hi
        obtain ⟨x₀, hx₀⟩ := hP_nonempty
        have hcx_nonpos : c ⬝ᵥ x ≤ 0 := by
          by_contra hcx
          have hcx_pos : 0 < c ⬝ᵥ x := lt_of_not_ge hcx
          let t : 𝕜 := (δ - c ⬝ᵥ x₀ + 1) / (c ⬝ᵥ x)
          have ht_nonneg : 0 ≤ t := by
            dsimp [t]
            refine div_nonneg ?_ hcx_pos.le
            linarith [hvalid' hx₀]
          have hxt : x₀ + t • x ∈ {x : n → 𝕜 | A *ᵥ x ≤ b} := by
            intro i
            have hmuli : t * (A *ᵥ x) i ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos ht_nonneg (hdir i)
            have hsum : (A *ᵥ x₀) i + t * (A *ᵥ x) i ≤ b i := by
              linarith [hx₀ i]
            simpa [Matrix.mulVec_add, Matrix.mulVec_smul] using hsum
          have hxt_valid : c ⬝ᵥ (x₀ + t • x) ≤ δ := hvalid' hxt
          have ht_mul : t * (c ⬝ᵥ x) = δ - c ⬝ᵥ x₀ + 1 := by
            dsimp [t]
            field_simp [hcx_pos.ne']
          have : δ + 1 ≤ δ := by
            calc
              δ + 1 = c ⬝ᵥ x₀ + t * (c ⬝ᵥ x) := by
                linarith
              _ = c ⬝ᵥ (x₀ + t • x) := by
                rw [dotProduct_add, dotProduct_smul]
                simp [smul_eq_mul]
              _ ≤ δ := hxt_valid
          linarith
        simpa [x, α, hα_zero, hdual_eval] using hcx_nonpos
  have hcertificate :
      (∃ u : m → 𝕜, 0 ≤ u ∧ u ᵥ* A = c ∧ u ⬝ᵥ b ≤ δ) ↔
        ∀ w : (n ⊕ Unit) → 𝕜, w ᵥ* M ≤ 0 → w ⬝ᵥ d ≤ 0 := by
    exact hfeasible.symm.trans <|
      feasible_nonnegative_linear_system_iff_nonpositive_row_multipliers M d
  exact hdual.symm.trans hcertificate.symm

end OrderedField

/-- A valid inequality `c ⬝ᵥ x ≤ δ` on a nonempty finite system `A *ᵥ x ≤ b`
is certified by a nonnegative row multiplier `u` with `u ᵥ* A = c` and `u ⬝ᵥ b ≤ δ`. -/
lemma exists_nonneg_row_multiplier_of_valid_inequality
    {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ)
    (b : m → ℝ)
    (c : n → ℝ)
    (δ : ℝ)
    (hP_nonempty : Set.Nonempty {x : n → ℝ | A *ᵥ x ≤ b})
    (hvalid : ∀ ⦃x : n → ℝ⦄, x ∈ {x : n → ℝ | A *ᵥ x ≤ b} → c ⬝ᵥ x ≤ δ) :
    ∃ u : m → ℝ, 0 ≤ u ∧ u ᵥ* A = c ∧ u ⬝ᵥ b ≤ δ := by
  exact (valid_iff_exists_nonneg_row_multiplier A b c δ hP_nonempty).mp hvalid

end

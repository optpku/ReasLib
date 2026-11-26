module

public import ReasLib.Optimization.Constraints.ExposedFace
public import ReasLib.Optimization.LinearProgramming
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import ReasLib.Optimization.Constraints.ValidInequality.RowMultiplier

open scoped BigOperators Matrix

public section

/-- The subset of `{x | A *ᵥ x ≤ b}` cut out by making every row in `I` active. -/
@[expose] def active_constraint_face {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (I : Set (Fin m)) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ |
    (∀ i : Fin m, i ∈ I → (A *ᵥ x) i = b i) ∧
    (∀ i : Fin m, i ∉ I → (A *ᵥ x) i ≤ b i)}

/-- A point belongs to the face with active rows `I` exactly when the rows in `I` hold
at equality and all remaining rows satisfy their inequalities. -/
theorem mem_active_constraint_face_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {I : Set (Fin m)} {x : Fin n → ℝ} :
    x ∈ active_constraint_face A b I ↔
      (∀ i : Fin m, i ∈ I → (A *ᵥ x) i = b i) ∧
      (∀ i : Fin m, i ∉ I → (A *ᵥ x) i ≤ b i) := by
  -- This is exactly the defining predicate of `active_constraint_face`.
  rfl

/-- Every point of the active-constraint face is feasible for the system `A *ᵥ x ≤ b`. -/
lemma mem_polyhedron_of_mem_active_constraint_face
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {I : Set (Fin m)}
    {x : Fin n → ℝ} (hx : x ∈ active_constraint_face A b I) :
    x ∈ primal_feasible_region A b := by
  change A *ᵥ x ≤ b
  -- Split according to whether the row is prescribed to be active.
  rcases hx with ⟨hactive, hinactive⟩
  intro i
  by_cases hi : i ∈ I
  · exact le_of_eq (hactive i hi)
  · exact hinactive i hi

/-- Activating one row means staying feasible and forcing that row to hold at equality. -/
theorem active_constraint_face_singleton_eq
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (j : Fin m) :
    active_constraint_face A b ({j} : Set (Fin m)) =
      face_set (primal_feasible_region A b) (A j) (b j) := by
  ext x
  rw [mem_face_set_iff]
  constructor
  · intro hx
    refine ⟨mem_polyhedron_of_mem_active_constraint_face hx, ?_⟩
    simpa [Matrix.mulVec] using (mem_active_constraint_face_iff.mp hx).1 j (by simp)
  · rintro ⟨hxP, hxj⟩
    have hxP' : A *ᵥ x ≤ b := hxP
    refine (mem_active_constraint_face_iff).2 ?_
    constructor
    · intro i hi
      have hij : i = j := by simpa using hi
      simpa [hij, Matrix.mulVec] using hxj
    · intro i hi
      exact hxP' i

/-- For every set `I` of row indices, the feasible points of `A *ᵥ x ≤ b` at which the
rows in `I` are active form an exposed face. The section can be empty. -/
theorem active_constraint_face_isExposed
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Set (Fin m)) :
    IsExposed ℝ (primal_feasible_region A b) (active_constraint_face A b I) := by
  classical
  let s := I.toFinite.toFinset
  let c : Fin n → ℝ := s.sum (fun i ↦ A i)
  let δ : ℝ := s.sum b
  have hrow_sum (x : Fin n → ℝ) : c ⬝ᵥ x = s.sum (fun i ↦ (A *ᵥ x) i) :=
    sum_dotProduct s (fun i ↦ A i) x
  have hvalid : is_valid_inequality (primal_feasible_region A b) c δ := by
    apply is_valid_inequality_iff.mpr
    intro x hx
    rw [hrow_sum]
    exact Finset.sum_le_sum (fun i _ ↦ hx i)
  have hface_eq : active_constraint_face A b I = face_set (primal_feasible_region A b) c δ := by
    ext x
    rw [mem_face_set_iff, hrow_sum]
    constructor
    · intro hx
      refine ⟨mem_polyhedron_of_mem_active_constraint_face hx, ?_⟩
      exact Finset.sum_congr rfl (fun i hi ↦
        (mem_active_constraint_face_iff.mp hx).1 i (by simpa [s] using hi))
    · rintro ⟨hxP, hsum⟩
      have hactive : ∀ i ∈ s, (A *ᵥ x) i = b i :=
        (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hxP i)).mp hsum
      exact mem_active_constraint_face_iff.mpr
        ⟨fun i hi ↦ hactive i (by simpa [s] using hi), fun i _ ↦ hxP i⟩
  rw [hface_eq]
  exact isExposed_face_set_of_valid_inequality hvalid

/-- If `c ⬝ᵥ x ≤ δ` is valid on the primal feasible region and is attained there, it is a
nonnegative combination of the rows with exact right-hand side `u ⬝ᵥ b = δ`. -/
theorem exists_nonneg_multiplier_of_attained_valid_inequality
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (δ : ℝ)
    (hvalid : is_valid_inequality (primal_feasible_region A b) c δ)
    (hattained : (face_set (primal_feasible_region A b) c δ).Nonempty) :
    ∃ u : Fin m → ℝ, (∀ i : Fin m, 0 ≤ u i) ∧ u ᵥ* A = c ∧ u ⬝ᵥ b = δ := by
  obtain ⟨x₀, hx₀_face⟩ := hattained
  have hx₀_polyhedron : x₀ ∈ primal_feasible_region A b := (mem_face_set_iff.mp hx₀_face).1
  have hx₀_eq : c ⬝ᵥ x₀ = δ := (mem_face_set_iff.mp hx₀_face).2
  have hP_nonempty : (primal_feasible_region A b).Nonempty := ⟨x₀, hx₀_polyhedron⟩
  obtain ⟨u, hu_nonneg, hrow, hub_le⟩ :=
    (is_valid_inequality.iff_exists_nonneg_row_multiplier A b c δ hP_nonempty).mp hvalid
  have hδ_le : δ ≤ u ⬝ᵥ b := by
    -- Evaluate the multiplier certificate at a point where the valid inequality is tight.
    calc
      δ = c ⬝ᵥ x₀ := hx₀_eq.symm
      _ = (u ᵥ* A) ⬝ᵥ x₀ := by
        rw [← hrow]
      _ = u ⬝ᵥ (A *ᵥ x₀) := by
        rw [← Matrix.dotProduct_mulVec]
      _ ≤ u ⬝ᵥ b := by
        -- Nonnegative weights preserve the rowwise feasibility inequality `A *ᵥ x₀ ≤ b`.
        exact dotProduct_le_dotProduct_of_nonneg_left hx₀_polyhedron hu_nonneg
  have hδ_eq : u ⬝ᵥ b = δ := le_antisymm hub_le hδ_le
  refine ⟨u, ?_, hrow, hδ_eq⟩
  -- Convert the pointwise nonnegativity certificate into the theorem's explicit form.
  intro i
  exact hu_nonneg i

/-- If `u` is a nonnegative row multiplier with `u ᵥ* A = c` and `u ⬝ᵥ b = δ`, the
equality section of the primal feasible region for `c ⬝ᵥ x = δ` consists exactly of the
feasible points where every row with positive multiplier is active. -/
lemma mem_face_set_iff_mem_active_constraint_face_of_support
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ} {δ : ℝ}
    {u : Fin m → ℝ} (hu : ∀ i : Fin m, 0 ≤ u i) (hrow : u ᵥ* A = c) (hδ : u ⬝ᵥ b = δ)
    {x : Fin n → ℝ} :
    x ∈ face_set (primal_feasible_region A b) c δ ↔
      x ∈ active_constraint_face A b {i : Fin m | 0 < u i} := by
  rw [mem_face_set_iff]
  constructor
  · rintro ⟨hxP, hxEq⟩
    have hxP' : A *ᵥ x ≤ b := hxP
    refine (mem_active_constraint_face_iff).2 ?_
    constructor
    · intro i hi
      -- Equality of the weighted slacks forces every positive-weight row to be active.
      have hslack_dot_zero : u ⬝ᵥ (b - A *ᵥ x) = 0 := by
        calc
          u ⬝ᵥ (b - A *ᵥ x) = u ⬝ᵥ b - u ⬝ᵥ (A *ᵥ x) := by
            rw [dotProduct_sub]
          _ = δ - c ⬝ᵥ x := by
            rw [hδ, ← hrow, Matrix.dotProduct_mulVec]
          _ = 0 := by
            rw [hxEq, sub_self]
      have hterm_zero :
          ∀ i : Fin m, u i * (b i - (A *ᵥ x) i) = 0 := by
        have hsum_zero :
            ∑ i : Fin m, u i * (b i - (A *ᵥ x) i) = 0 := by
          simpa [dotProduct] using hslack_dot_zero
        have hzero_on_univ :
            ∀ i ∈ (Finset.univ : Finset (Fin m)), u i * (b i - (A *ᵥ x) i) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg
            (fun i hiFin ↦ mul_nonneg (hu i) (sub_nonneg.mpr (hxP' i)))).1 hsum_zero
        intro i
        exact hzero_on_univ i (Finset.mem_univ i)
      have hslack_zero : b i - (A *ᵥ x) i = 0 := by
        exact (mul_eq_zero.mp (hterm_zero i)).resolve_left (ne_of_gt hi)
      exact (sub_eq_zero.mp hslack_zero).symm
    · intro i hi
      exact hxP' i
  · intro hx
    have hxP : x ∈ primal_feasible_region A b :=
      mem_polyhedron_of_mem_active_constraint_face hx
    refine (mem_face_set_iff).2 ⟨hxP, ?_⟩
    have hu_zero :
        ∀ i : Fin m, i ∉ ({i : Fin m | 0 < u i} : Set (Fin m)) → u i = 0 := by
      intro i hi
      exact le_antisymm (le_of_not_gt hi) (hu i)
    have hterm_eq :
        ∀ i : Fin m, u i * (A *ᵥ x) i = u i * b i := by
      intro i
      by_cases hi : 0 < u i
      · rw [(mem_active_constraint_face_iff.mp hx).1 i hi]
      · simp [hu_zero i hi]
    have hdot_eq : u ⬝ᵥ (A *ᵥ x) = u ⬝ᵥ b := by
      unfold dotProduct
      exact Finset.sum_congr rfl (fun i hi ↦ hterm_eq i)
    calc
      c ⬝ᵥ x = (u ᵥ* A) ⬝ᵥ x := by
        rw [hrow]
      _ = u ⬝ᵥ (A *ᵥ x) := by
        rw [← Matrix.dotProduct_mulVec]
      _ = u ⬝ᵥ b := hdot_eq
      _ = δ := hδ

/-- Every nonempty exposed face of the primal feasible region of `A *ᵥ x ≤ b` is the
active-constraint face for some subset of its defining rows. -/
theorem exists_eq_active_constraint_face_of_isExposed
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (F : Set (Fin n → ℝ))
    (hF_face : IsExposed ℝ (primal_feasible_region A b) F)
    (hF_nonempty : F.Nonempty) :
    ∃ I : Set (Fin m), F = active_constraint_face A b I := by
  obtain ⟨c, δ, hvalid, hF_section⟩ :=
    hF_face.exists_eq_face_set_of_nonempty hF_nonempty
  obtain ⟨u, hu, hrow, hδ⟩ :=
    exists_nonneg_multiplier_of_attained_valid_inequality A b c δ hvalid <| hF_section ▸ hF_nonempty
  refine ⟨{i : Fin m | 0 < u i}, ?_⟩
  ext x
  rw [hF_section, mem_face_set_iff_mem_active_constraint_face_of_support hu hrow hδ]

/-- The doubled row matrix retains the original rows of `A` and appends their negatives
on the active index set `I`, with zero rows at all other appended indices. -/
@[expose] noncomputable def activeConstraintFaceMatrix
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (I : Set (Fin m)) :
    Matrix (Fin (m + m)) (Fin n) ℝ := by
  classical
  exact Fin.append A (fun i' j ↦ if i' ∈ I then -A i' j else 0)

/-- The doubled right-hand side retains `b` and appends its negation on the active index set `I`,
with zero entries at all other appended indices. -/
@[expose] noncomputable def activeConstraintFaceRhs {m : ℕ} (b : Fin m → ℝ) (I : Set (Fin m)) :
    Fin (m + m) → ℝ := by
  classical
  exact Fin.append b (fun i' ↦ if i' ∈ I then -b i' else 0)

/-- The first block of auxiliary rows is the original matrix. -/
lemma activeConstraintFaceMatrix_castAdd
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (I : Set (Fin m)) (i : Fin m) :
    activeConstraintFaceMatrix A I (Fin.castAdd m i) = A i := by
  simp [activeConstraintFaceMatrix]

/-- An appended auxiliary row indexed by `i ∈ I` is `-A i`. -/
lemma activeConstraintFaceMatrix_natAdd_of_mem
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (I : Set (Fin m)) (i : Fin m) (hi : i ∈ I) :
    activeConstraintFaceMatrix A I (Fin.natAdd m i) = -A i := by
  ext j
  rw [activeConstraintFaceMatrix, Fin.append_right]
  simp [hi]

/-- An appended auxiliary row indexed by `i ∉ I` is the zero row. -/
lemma activeConstraintFaceMatrix_natAdd_of_not_mem
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (I : Set (Fin m)) (i : Fin m) (hi : i ∉ I) :
    activeConstraintFaceMatrix A I (Fin.natAdd m i) = 0 := by
  ext j
  rw [activeConstraintFaceMatrix, Fin.append_right]
  simp [hi]

/-- An appended auxiliary row indexed by `i ∈ I` evaluates to the
negative of the original row under `mulVec`. -/
lemma activeConstraintFaceMatrix_mulVec_natAdd_of_mem
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (I : Set (Fin m)) (x : Fin n → ℝ)
    (i : Fin m) (hi : i ∈ I) :
    (activeConstraintFaceMatrix A I *ᵥ x) (Fin.natAdd m i) = -((A *ᵥ x) i) := by
  rw [Matrix.mulVec, activeConstraintFaceMatrix_natAdd_of_mem A I i hi]
  exact neg_dotProduct (A i) x

/-- An appended auxiliary row indexed by `i ∉ I` evaluates to `0`
under `mulVec`. -/
lemma activeConstraintFaceMatrix_mulVec_natAdd_of_not_mem
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (I : Set (Fin m)) (x : Fin n → ℝ)
    (i : Fin m) (hi : i ∉ I) :
    (activeConstraintFaceMatrix A I *ᵥ x) (Fin.natAdd m i) = 0 := by
  rw [Matrix.mulVec, activeConstraintFaceMatrix_natAdd_of_not_mem A I i hi]
  simp

/-- The first block of auxiliary right-hand sides is the original
vector `b`. -/
lemma activeConstraintFaceRhs_castAdd
    {m : ℕ} (b : Fin m → ℝ) (I : Set (Fin m)) (i : Fin m) :
    activeConstraintFaceRhs b I (Fin.castAdd m i) = b i := by
  simp [activeConstraintFaceRhs]

/-- An appended auxiliary right-hand side indexed by `i ∈ I` is
`-b i`. -/
lemma activeConstraintFaceRhs_natAdd_of_mem
    {m : ℕ} (b : Fin m → ℝ) (I : Set (Fin m)) (i : Fin m) (hi : i ∈ I) :
    activeConstraintFaceRhs b I (Fin.natAdd m i) = -b i := by
  rw [activeConstraintFaceRhs, Fin.append_right]
  simp [hi]

/-- An appended auxiliary right-hand side indexed by `i ∉ I` is `0`. -/
lemma activeConstraintFaceRhs_natAdd_of_not_mem
    {m : ℕ} (b : Fin m → ℝ) (I : Set (Fin m)) (i : Fin m) (hi : i ∉ I) :
    activeConstraintFaceRhs b I (Fin.natAdd m i) = 0 := by
  rw [activeConstraintFaceRhs, Fin.append_right]
  simp [hi]

/-- The auxiliary matrix system cuts out exactly the prescribed
active-constraint face. -/
lemma active_constraint_face_eq_polyhedronAux
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (I : Set (Fin m)) :
    active_constraint_face A b I =
      primal_feasible_region (activeConstraintFaceMatrix A I) (activeConstraintFaceRhs b I) := by
  ext x
  constructor
  · intro hx
    change activeConstraintFaceMatrix A I *ᵥ x ≤ activeConstraintFaceRhs b I
    intro p
    refine Fin.addCases ?_ ?_ p
    · intro i
      by_cases hi : i ∈ I
      · simpa [activeConstraintFaceMatrix, activeConstraintFaceRhs, Matrix.mulVec] using
          le_of_eq ((mem_active_constraint_face_iff.mp hx).1 i hi)
      · simpa [activeConstraintFaceMatrix, activeConstraintFaceRhs, Matrix.mulVec] using
          (mem_active_constraint_face_iff.mp hx).2 i hi
    · intro i
      by_cases hi : i ∈ I
      · have hi_eq : (A *ᵥ x) i = b i := (mem_active_constraint_face_iff.mp hx).1 i hi
        rw [activeConstraintFaceRhs_natAdd_of_mem b I i hi]
        rw [Matrix.mulVec, activeConstraintFaceMatrix_natAdd_of_mem A I i hi]
        have hneg_eq : (-A i) ⬝ᵥ x = -b i := by
          simpa [Matrix.mulVec, hi_eq]
        exact le_of_eq hneg_eq
      · rw [activeConstraintFaceRhs_natAdd_of_not_mem b I i hi]
        rw [Matrix.mulVec, activeConstraintFaceMatrix_natAdd_of_not_mem A I i hi]
        simp
  · intro hx
    refine (mem_active_constraint_face_iff).2 ?_
    constructor
    · intro i hi
      have hfalse : (A *ᵥ x) i ≤ b i := by
        simpa [activeConstraintFaceMatrix, activeConstraintFaceRhs, Matrix.mulVec] using
          hx (Fin.castAdd m i)
      have htrue : b i ≤ (A *ᵥ x) i := by
        have htrue' := hx (Fin.natAdd m i)
        rw [activeConstraintFaceRhs_natAdd_of_mem b I i hi] at htrue'
        rw [activeConstraintFaceMatrix_mulVec_natAdd_of_mem A I x i hi] at htrue'
        have hneg : -((A *ᵥ x) i) ≤ -b i := htrue'
        linarith
      linarith
    · intro i hi
      simpa [activeConstraintFaceMatrix, activeConstraintFaceRhs, Matrix.mulVec] using
        hx (Fin.castAdd m i)

/-- The auxiliary matrix has the same kernel as the original matrix,
because the added rows are either duplicates with a minus sign or trivial zero rows. -/
lemma activeConstraintFaceMatrix_mulVec_eq_zero_iff
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (I : Set (Fin m)) (r : Fin n → ℝ) :
    activeConstraintFaceMatrix A I *ᵥ r = 0 ↔ A *ᵥ r = 0 := by
  constructor
  · intro h
    ext i
    have hi := congrArg (fun v ↦ v (Fin.castAdd m i)) h
    simpa [activeConstraintFaceMatrix, Matrix.mulVec] using hi
  · intro h
    ext p
    refine Fin.addCases ?_ ?_ p
    · intro i
      simpa [activeConstraintFaceMatrix, Matrix.mulVec] using congrArg (fun v ↦ v i) h
    · intro i
      by_cases hi : i ∈ I
      · have hi_zero : (A *ᵥ r) i = 0 := by
          simpa using congrArg (fun v ↦ v i) h
        rw [Pi.zero_apply]
        rw [activeConstraintFaceMatrix_mulVec_natAdd_of_mem A I r i hi]
        have hneg_zero : -((A *ᵥ r) i) = 0 := by
          simpa using congrArg (fun t : ℝ ↦ -t) hi_zero
        exact hneg_zero
      · rw [Pi.zero_apply]
        rw [activeConstraintFaceMatrix_mulVec_natAdd_of_not_mem A I r i hi]

/-- A face of an active-constraint face is again an ambient
active-constraint face, obtained by activating more of the original rows. -/
lemma exists_ambient_activeConstraintFace_of_face_of_activeConstraintFace
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {I : Set (Fin m)}
    {G : Set (Fin n → ℝ)}
    (_hF_nonempty : (active_constraint_face A b I).Nonempty)
    (hG : IsExposed ℝ (active_constraint_face A b I) G)
    (hG_nonempty : G.Nonempty) :
    ∃ J : Set (Fin m), I ⊆ J ∧ G = active_constraint_face A b J := by
  let A' : Matrix (Fin (m + m)) (Fin n) ℝ := activeConstraintFaceMatrix A I
  let b' : Fin (m + m) → ℝ := activeConstraintFaceRhs b I
  have hG' : IsExposed ℝ (primal_feasible_region A' b') G := by
    simpa [A', b', active_constraint_face_eq_polyhedronAux] using hG
  obtain ⟨K, hK⟩ := exists_eq_active_constraint_face_of_isExposed A' b' G hG' hG_nonempty
  let J : Set (Fin m) := I ∪ {i : Fin m | Fin.castAdd m i ∈ K}
  refine ⟨J, Set.subset_union_left, ?_⟩
  ext x
  rw [hK, mem_active_constraint_face_iff, mem_active_constraint_face_iff]
  constructor
  · rintro ⟨hEq, hLe⟩
    constructor
    · intro i hiJ
      rw [Set.mem_union] at hiJ
      rcases hiJ with hiI | hiK
      · have hfalse_le : (A *ᵥ x) i ≤ b i := by
          by_cases hKfalse : Fin.castAdd m i ∈ K
          · have hEq' := hEq (Fin.castAdd m i) hKfalse
            simpa [A', b', activeConstraintFaceMatrix, activeConstraintFaceRhs, Matrix.mulVec]
              using le_of_eq hEq'
          · simpa [A', b', activeConstraintFaceMatrix, activeConstraintFaceRhs, Matrix.mulVec]
              using hLe (Fin.castAdd m i) hKfalse
        have htrue_le : b i ≤ (A *ᵥ x) i := by
          by_cases hKtrue : Fin.natAdd m i ∈ K
          · have hEq' := hEq (Fin.natAdd m i) hKtrue
            have hEq'' :
                (activeConstraintFaceMatrix A I *ᵥ x) (Fin.natAdd m i) =
                  activeConstraintFaceRhs b I (Fin.natAdd m i) := by
              simpa [A', b'] using hEq'
            have hneg_eq : -((A *ᵥ x) i) = -b i := by
              rw [activeConstraintFaceMatrix_mulVec_natAdd_of_mem A I x i hiI] at hEq''
              rw [activeConstraintFaceRhs_natAdd_of_mem b I i hiI] at hEq''
              exact hEq''
            linarith
          · have hineq := hLe (Fin.natAdd m i) hKtrue
            have hineq' :
                (activeConstraintFaceMatrix A I *ᵥ x) (Fin.natAdd m i) ≤
                  activeConstraintFaceRhs b I (Fin.natAdd m i) := by
              simpa [A', b'] using hineq
            have hneg_le : -((A *ᵥ x) i) ≤ -b i := by
              rw [activeConstraintFaceMatrix_mulVec_natAdd_of_mem A I x i hiI] at hineq'
              rw [activeConstraintFaceRhs_natAdd_of_mem b I i hiI] at hineq'
              exact hineq'
            linarith
        linarith
      · have hEq' := hEq (Fin.castAdd m i) hiK
        simpa [A', b', activeConstraintFaceMatrix, activeConstraintFaceRhs, Matrix.mulVec]
          using hEq'
    · intro i hiJ
      have hiI : i ∉ I := by
        intro hiI
        rw [Set.mem_union] at hiJ
        exact hiJ (Or.inl hiI)
      have hiK : Fin.castAdd m i ∉ K := by
        intro hiK
        rw [Set.mem_union] at hiJ
        exact hiJ (Or.inr hiK)
      simpa [A', b', activeConstraintFaceMatrix, activeConstraintFaceRhs, Matrix.mulVec] using
        hLe (Fin.castAdd m i) hiK
  · rintro ⟨hEq, hLe⟩
    constructor
    · rw [Fin.forall_fin_add]
      constructor
      · intro i hpK
        have hiJ : i ∈ J := by
          rw [Set.mem_union]
          exact Or.inr hpK
        simpa [A', b', activeConstraintFaceMatrix, activeConstraintFaceRhs, Matrix.mulVec] using
          hEq i hiJ
      · intro i hpK
        by_cases hiI : i ∈ I
        · have hiJ : i ∈ J := Set.mem_union_left _ hiI
          have hEq' : (A *ᵥ x) i = b i := hEq i hiJ
          have hneg_eq : -((A *ᵥ x) i) = -b i := by
            simpa using congrArg (fun t : ℝ ↦ -t) hEq'
          have haux_eq :
              (activeConstraintFaceMatrix A I *ᵥ x) (Fin.natAdd m i) =
                activeConstraintFaceRhs b I (Fin.natAdd m i) := by
            rw [activeConstraintFaceMatrix_mulVec_natAdd_of_mem A I x i hiI]
            rw [activeConstraintFaceRhs_natAdd_of_mem b I i hiI]
            exact hneg_eq
          simpa [A', b'] using haux_eq
        · have haux_eq :
              (activeConstraintFaceMatrix A I *ᵥ x) (Fin.natAdd m i) =
                activeConstraintFaceRhs b I (Fin.natAdd m i) := by
            rw [activeConstraintFaceMatrix_mulVec_natAdd_of_not_mem A I x i hiI]
            rw [activeConstraintFaceRhs_natAdd_of_not_mem b I i hiI]
          simpa [A', b'] using haux_eq
    · rw [Fin.forall_fin_add]
      constructor
      · intro i hpK
        by_cases hiJ : i ∈ J
        · simpa [A', b', activeConstraintFaceMatrix, activeConstraintFaceRhs, Matrix.mulVec] using
            le_of_eq (hEq i hiJ)
        · simpa [A', b', activeConstraintFaceMatrix, activeConstraintFaceRhs, Matrix.mulVec] using
            hLe i hiJ
      · intro i hpK
        by_cases hiI : i ∈ I
        · have hiJ : i ∈ J := Set.mem_union_left _ hiI
          have hEq' : (A *ᵥ x) i = b i := hEq i hiJ
          have hneg_eq : -((A *ᵥ x) i) = -b i := by
            simpa using congrArg (fun t : ℝ ↦ -t) hEq'
          have haux_le :
              (activeConstraintFaceMatrix A I *ᵥ x) (Fin.natAdd m i) ≤
                activeConstraintFaceRhs b I (Fin.natAdd m i) := by
            rw [activeConstraintFaceMatrix_mulVec_natAdd_of_mem A I x i hiI]
            rw [activeConstraintFaceRhs_natAdd_of_mem b I i hiI]
            exact le_of_eq hneg_eq
          simpa [A', b'] using haux_le
        · have haux_le :
              (activeConstraintFaceMatrix A I *ᵥ x) (Fin.natAdd m i) ≤
                activeConstraintFaceRhs b I (Fin.natAdd m i) := by
            rw [activeConstraintFaceMatrix_mulVec_natAdd_of_not_mem A I x i hiI]
            rw [activeConstraintFaceRhs_natAdd_of_not_mem b I i hiI]
          simpa [A', b'] using haux_le

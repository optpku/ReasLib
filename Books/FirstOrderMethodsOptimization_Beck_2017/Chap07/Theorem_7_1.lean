module

public import ReasLib.Order.Rearrangement
public import ReasLib.LinearAlgebra.Matrix.Permutation
public import ReasLib.LinearAlgebra.Matrix.OrthogonalGroup
public import ReasLib.LinearAlgebra.Matrix.Diag
public import ReasLib.Analysis.InnerProductSpace.Symmetric
public import ReasLib.Analysis.Matrix.Spectrum
public import ReasLib.Geometry.Convex.Matrix.DoublyStochastic
public import ReasLib.Analysis.Matrix.Fan

open Matrix
open scoped BigOperators Matrix

noncomputable section

variable {n : ℕ}

/- Helper for Theorem 7.1: the eigenvalue lists of two Hermitian matrices monovary because they
come from the same reindexing of the decreasing `eigenvalues₀` lists. -/
#check (hermitian_eigenvalues_monovary :
    ∀ {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian),
    Monovary hA.eigenvalues hB.eigenvalues)

/- Helper for Theorem 7.1: the ordered Hermitian eigenvalue list on `Fin n`, obtained from
mathlib's decreasing `eigenvalues₀` by the canonical `Fin.cast` reindexing.
Canonical owner: ReasLib.Analysis.Matrix.Spectrum. The exact conversion is
(⟨A, hA.isSelfAdjoint⟩ : symmetricMatrices n). Its defining equation is
i ↦ hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i); proof irrelevance
identifies the Hermitian proofs in the two presentations. -/
#check (symmetric_eigenvalue_function : symmetricMatrices n → Fin n → ℝ)

/- Helper for Theorem 7.1: the ordered Hermitian eigenvalue list is antitone on `Fin n`. -/
#check (symmetric_eigenvalue_function_antitone :
    ∀ X : symmetricMatrices n, Antitone (symmetric_eigenvalue_function X))

/- Helper for Theorem 7.1: the theorem's `eigenvalues` coordinates differ from the ordered
`eigenvalues₀` coordinates by a single fixed permutation of `Fin n`. -/
#check (exists_ordered_hermitian_eigenvalues_reindex_perm :
    ∃ σ : Equiv.Perm (Fin n), ∀ {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian),
      hA.eigenvalues = symmetric_eigenvalue_function (⟨A, hA.isSelfAdjoint⟩ : symmetricMatrices n) ∘ σ)

/- Helper for Theorem 7.1: squaring the entries of an orthogonal matrix produces a doubly
stochastic matrix. -/
#check (orthogonal_entrywise_sq_mem_doubly_stochastic :
    ∀ (Q : Matrix.orthogonalGroup (Fin n) ℝ),
    (fun i j : Fin n => (Q i j)^2 : Matrix (Fin n) (Fin n) ℝ) ∈ doublyStochastic ℝ (Fin n))

/- Helper for Theorem 7.1: the diagonal entries of an orthogonal conjugate of a diagonal matrix
are weighted by squared entries of the orthogonal matrix. -/
#check (diagonal_conj_entry :
    ∀ (y : Fin n → ℝ) (Q : Matrix.orthogonalGroup (Fin n) ℝ) (i : Fin n),
    (((Q : Matrix (Fin n) (Fin n) ℝ) * diagonal y * ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)) i i) = ∑ j, (Q i j)^2 * y j)

/- Helper for Theorem 7.1: after diagonalizing both matrices, the trace pairing becomes the dot
product against the doubly stochastic matrix of squared orthogonal entries. -/
#check (orthogonal_trace_reduction :
    ∀ (x y : Fin n → ℝ) (Q : Matrix.orthogonalGroup (Fin n) ℝ),
    trace (diagonal x * (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal y * ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)) =
      dotProduct x ((fun i j : Fin n => (Q i j)^2 : Matrix (Fin n) (Fin n) ℝ) *ᵥ y))

/- Helper for Theorem 7.1: a doubly stochastic matrix does not increase the dot product of two
monovarying real vectors. -/
#check (doubly_stochastic_dotProduct_le_of_monovary :
    ∀ (x y : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hxy : Monovary x y) (hP : P ∈ doublyStochastic ℝ (Fin n)),
    dotProduct x (P *ᵥ y) ≤ dotProduct x y)

/- Helper for Theorem 7.1: equality in the Birkhoff expansion forces each permutation with
positive weight to be an equality case of the rearrangement inequality. -/
#check (fan_equality_implies_positive_weight_perm_monovary :
    ∀ (x y : Fin n → ℝ)
    (w : Equiv.Perm (Fin n) → ℝ) (hw_nonneg : ∀ σ, 0 ≤ w σ) (hw_sum : ∑ σ, w σ = 1)
    (hxy : Monovary x y)
    (hEq : dotProduct x (((∑ σ, w σ • σ.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) = dotProduct x y),
    ∀ σ, 0 < w σ → Monovary x (y ∘ σ))

/- Helper for Theorem 7.1: if a permutation preserves equality in the rearrangement step, then
every strict spectral cut of `y` is sent to an upward-closed set for the `x`-order. -/
#check (positive_weight_perm_preserves_strict_y_cuts :
    ∀ {x y : Fin n → ℝ} (hy : Antitone y) {σ : Equiv.Perm (Fin n)}
    (hmono : Monovary x (y ∘ σ)) (m : Fin n) (hm : (m : ℕ) + 1 < n)
    (hgap : y m > y ⟨m.1 + 1, hm⟩) {i j : Fin n}
    (hi : σ i ≤ m) (hj : ⟨m.1 + 1, hm⟩ ≤ σ j),
    x i ≥ x j)

/- Helper for Theorem 7.1: for a strict `y`-cut, the corresponding prefix-indicator along a
permutation is itself monovary with `x`. -/
#check (strict_y_cut_indicator_monovary :
    ∀ {x y : Fin n → ℝ} (hy : Antitone y) {σ : Equiv.Perm (Fin n)}
    (hmono : Monovary x (y ∘ σ)) (m : Fin n) (hm : (m : ℕ) + 1 < n)
    (hgap : y m > y ⟨m.1 + 1, hm⟩),
    Monovary x (fun i => if σ i ≤ m then (1 : ℝ) else 0))

/- Helper for Theorem 7.1: if a permutation preserves equality at a strict `y`-cut, then the
corresponding `0/1` prefix indicator has the same pairing with `x` as the unpermuted indicator. -/
#check (strict_y_cut_indicator_dotProduct_eq :
    ∀ {x y : Fin n → ℝ} (hy : Antitone y) (hxy : Monovary x y) {σ : Equiv.Perm (Fin n)}
    (hmono : Monovary x (y ∘ σ)) (m : Fin n) (hm : (m : ℕ) + 1 < n)
    (hgap : y m > y ⟨m.1 + 1, hm⟩),
    ∑ i, x i * (if σ i ≤ m then (1 : ℝ) else 0) =
      dotProduct x (fun i => if i ≤ m then (1 : ℝ) else 0))

/- Helper for Theorem 7.1: the Birkhoff convex combination preserves equality for every strict
binary prefix indicator coming from a strict spectral gap of `y`. -/
#check (strict_y_cut_prefix_indicator_equality :
    ∀ {x y : Fin n → ℝ} (w : Equiv.Perm (Fin n) → ℝ) (hw_nonneg : ∀ σ, 0 ≤ w σ)
    (hw_sum : ∑ σ, w σ = 1) (hxy : Monovary x y)
    (hPermMonovary : ∀ σ, 0 < w σ → Monovary x (y ∘ σ))
    (hy : Antitone y) (m : Fin n) (hm : (m : ℕ) + 1 < n)
    (hgap : y m > y ⟨m.1 + 1, hm⟩),
    dotProduct x
        (((∑ σ, w σ • σ.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ
          (fun i => if i ≤ m then (1 : ℝ) else 0)) =
      dotProduct x (fun i => if i ≤ m then (1 : ℝ) else 0))

/- Helper for Theorem 7.1: after conjugating the permutation support by the common reindexing
that identifies the theorem-level `eigenvalues` with the ordered `eigenvalues₀` coordinates,
every positive-weight permutation remains a rearrangement equality case in the ordered basis.
Private implementation in ReasLib/Analysis/Matrix/Fan.lean. -/

/- Helper for Theorem 7.1: the initial segment `{i | i ≤ r}` in `Fin n` has cardinal `r + 1`.
The filtered prefix is Finset.Iic r by Finset.filter_ge_eq_Iic. -/
#check (Fin.card_Iic : ∀ r : Fin n, (Finset.Iic r).card = r.1 + 1)

/- Helper for Theorem 7.1: a permutation sends exactly `m + 1` indices into the first
`m + 1` positions. -/
#check (perm_prefix_preimage_card :
    ∀ (π : Equiv.Perm (Fin n)) (m : Fin n),
    (Finset.univ.filter fun i : Fin n => π i ≤ m).card = m.1 + 1)

/- Helper for Theorem 7.1: a strict gap in an antitone sequence separates all indices across the
corresponding cut. -/
#check (antitone_strict_cut_separates :
    ∀ {x : Fin n → ℝ} (hx : Antitone x)
    (r : Fin n) (hr : (r : ℕ) + 1 < n)
    (hgap : x r > x ⟨r.1 + 1, hr⟩) {i j : Fin n}
    (hi : i ≤ r) (hj : r < j),
    x i > x j)

/- Helper for Theorem 7.1: a positive-weight permutation in the ordered equality case can only
cross a strict `x`/`y` cut in the direction allowed by the counting argument. -/
#check (ordered_positive_weight_perm_cut_support :
    ∀ {x y : Fin n → ℝ} (hx : Antitone x) (hy : Antitone y)
    {π : Equiv.Perm (Fin n)} (hmono : Monovary x (y ∘ π))
    (m : Fin n) (hm : (m : ℕ) + 1 < n) (hgap_y : y m > y ⟨m.1 + 1, hm⟩)
    (r : Fin n) (hr : (r : ℕ) + 1 < n) (hgap_x : x r > x ⟨r.1 + 1, hr⟩),
    ((m ≤ r → ∀ ⦃i : Fin n⦄, r < i → ¬ π i ≤ m) ∧
      (r < m → ∀ ⦃i : Fin n⦄, i ≤ r → ¬ m < π i)))

/- Helper for Theorem 7.1: summing the positive-weight cut-support restrictions over the ordered
Birkhoff decomposition yields the one-sided zero pattern needed for the equality case. -/
#check (ordered_strict_cut_birkhoff_zero_pattern :
    ∀ {x y : Fin n → ℝ} (hx : Antitone x) (hy : Antitone y)
    (w : Equiv.Perm (Fin n) → ℝ) (hw_nonneg : ∀ π, 0 ≤ w π)
    (hPermMonovary : ∀ π, 0 < w π → Monovary x (y ∘ π))
    (m : Fin n) (hm : (m : ℕ) + 1 < n) (hgap_y : y m > y ⟨m.1 + 1, hm⟩)
    (r : Fin n) (hr : (r : ℕ) + 1 < n) (hgap_x : x r > x ⟨r.1 + 1, hr⟩),
    ((m ≤ r → ∀ ⦃i j : Fin n⦄, r < i → j ≤ m →
        (((∑ π, w π • π.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j) = 0) ∧
      (r < m → ∀ ⦃i j : Fin n⦄, i ≤ r → m < j →
        (((∑ π, w π • π.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j) = 0)))

/- Helper for Theorem 7.1: after transporting both eigenbases by the common reindexing
permutation, the ordered Birkhoff matrix is exactly the orthostochastic matrix of the ordered
relative orthogonal matrix. -/
#check (ordered_birkhoff_matrix_eq_orthostochastic_conjugate :
    ∀ (Q : Matrix.orthogonalGroup (Fin n) ℝ) (w : Equiv.Perm (Fin n) → ℝ) (σ₀ : Equiv.Perm (Fin n))
    (hwP : ((∑ σ, w σ • σ.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = fun i j : Fin n => (Q i j)^2),
    let wOrd : Equiv.Perm (Fin n) → ℝ := fun π ↦ w (σ₀.symm.permCongr π)
    let QOrd : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ Q (σ₀.symm i) (σ₀.symm j)
    ((∑ π, wOrd π • π.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = fun i j => (QOrd i j)^2)

/- Helper for Theorem 7.1: reindexing the relative orthogonal matrix by the common permutation
preserves the left orthogonality relation `QOrd QOrdᵀ = 1`. -/
#check (ordered_relative_orthogonal_left :
    ∀ (Q : Matrix.orthogonalGroup (Fin n) ℝ) (σ₀ : Equiv.Perm (Fin n)),
    let QOrd : Matrix (Fin n) (Fin n) ℝ := Matrix.reindex σ₀ σ₀ (Q : Matrix (Fin n) (Fin n) ℝ)
    QOrd * QOrdᵀ = 1)

/- Helper for Theorem 7.1: reindexing the relative orthogonal matrix by the common permutation
preserves the right orthogonality relation `QOrdᵀ QOrd = 1`. -/
#check (ordered_relative_orthogonal_right :
    ∀ (Q : Matrix.orthogonalGroup (Fin n) ℝ) (σ₀ : Equiv.Perm (Fin n)),
    let QOrd : Matrix (Fin n) (Fin n) ℝ := Matrix.reindex σ₀ σ₀ (Q : Matrix (Fin n) (Fin n) ℝ)
    QOrdᵀ * QOrd = 1)

/- Helper for Theorem 7.1: the ordered orthostochastic identity upgrades a zero entry of the
transported Birkhoff matrix into an actual zero entry of the ordered relative orthogonal matrix.
Private implementation in ReasLib/Analysis/Matrix/Fan.lean. -/

/- Helper for Theorem 7.1: distinct ordered rows of the reindexed relative orthogonal matrix are
orthogonal, so their entrywise inner product is zero. -/
#check (ordered_relative_row_inner_eq_zero :
    ∀ (QOrd : Matrix (Fin n) (Fin n) ℝ) (hQOrd_left : QOrd * QOrdᵀ = 1) {i j : Fin n} (hij : i ≠ j),
    ∑ k, QOrd i k * QOrd j k = 0)

/- Helper for Theorem 7.1: a matrix commutes with a real diagonal matrix exactly when its entries
vanish across indices with distinct diagonal values. -/
#check (diagonal_commute_iff_off_block_zero :
    ∀ (x : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ),
    Commute (diagonal x) A ↔ ∀ i j, x i ≠ x j → A i j = 0)

/- Helper for Theorem 7.1: the ordered prefix projector obtained by conjugating a diagonal
`0/1` prefix indicator has the expected entrywise expansion against the rows of `QOrd`. -/
#check (ordered_prefix_projector_entry :
    ∀ (QOrd : Matrix (Fin n) (Fin n) ℝ) (m i j : Fin n),
    ((QOrd * diagonal (fun k : Fin n => if k ≤ m then (1 : ℝ) else 0) * QOrdᵀ) i j) =
      ∑ k, (if k ≤ m then (1 : ℝ) else 0) * QOrd i k * QOrd j k)

/- Helper for Theorem 7.1: if an antitone ordered list takes different values at `i < j`, then
some adjacent pair strictly drops between `i` and `j`. -/
#check (antitone_distinct_values_have_strict_cut_between :
    ∀ {x : Fin n → ℝ} (hx : Antitone x) {i j : Fin n} (hij : i < j) (hneq : x i ≠ x j),
    ∃ r : Fin n, ∃ hr : (r : ℕ) + 1 < n, i ≤ r ∧ r < j ∧ x r > x ⟨r.1 + 1, hr⟩)

/- Helper for Theorem 7.1: the ordered prefix projector is symmetric in its row and column
indices. -/
#check (ordered_prefix_projector_entry_symm :
    ∀ (QOrd : Matrix (Fin n) (Fin n) ℝ) (m i j : Fin n),
    ((QOrd * diagonal (fun k : Fin n => if k ≤ m then (1 : ℝ) else 0) * QOrdᵀ) i j) =
      ((QOrd * diagonal (fun k : Fin n => if k ≤ m then (1 : ℝ) else 0) * QOrdᵀ) j i))

/- Helper for Theorem 7.1: once a strict `xOrd`-cut `r` and a strict `yOrd`-cut `m` are fixed,
the transported Birkhoff zero pattern forces the ordered prefix projector to vanish across the
corresponding off-block rectangles.
Private implementation in ReasLib/Analysis/Matrix/Fan.lean. -/

/- Helper for Theorem 7.1: fixing a strict `yOrd`-cut upgrades the transported Birkhoff support
to full off-block vanishing for the corresponding ordered prefix projector across distinct
`xOrd`-levels.
Private implementation in ReasLib/Analysis/Matrix/Fan.lean. -/

/- Helper for Theorem 7.1: every strict `yOrd` prefix projector commutes with `diagonal xOrd`
once the ordered equality support has been upgraded to full off-block vanishing.
Private implementation in ReasLib/Analysis/Matrix/Fan.lean. -/

/- Helper for Theorem 7.1: the strict-prefix equality data rewrites the trace pairing against an
ordered prefix projector as the expected ordered prefix sum of `xOrd`.
Private implementation in ReasLib/Analysis/Matrix/Fan.lean. -/

/- Helper for Theorem 7.1: conjugating `diagonal xOrd` by the ordered relative orthogonal matrix
turns the strict-prefix commutation data into genuine commutation with `diagonal yOrd`.
Private implementation in ReasLib/Analysis/Matrix/Fan.lean. -/

/- Helper for Theorem 7.1: a symmetric operator that commutes with another operator preserves
each eigenspace of the latter, and its restriction to that eigenspace remains symmetric. -/
#check (symmetric_restrict_eigenspace_of_commute :
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C D : E →ₗ[ℝ] E} (hC : C.IsSymmetric) (hCD : Commute C D) (μ : ℝ),
    let hInv : ∀ v ∈ Module.End.eigenspace D μ, C v ∈ Module.End.eigenspace D μ :=
      fun _ hv => Module.End.mapsTo_genEigenspace_of_comm hCD.symm μ 1 hv
    (C.restrict hInv).IsSymmetric)

/- Helper for Theorem 7.1: commuting matrices induce commuting linear maps on Euclidean space. -/
#check (matrix_toEuclideanLin_commute_of_commute :
    ∀ (A B : Matrix (Fin n) (Fin n) ℝ) (hAB : Commute A B),
    Commute (Matrix.toEuclideanLin A) (Matrix.toEuclideanLin B))

/- Helper for Theorem 7.1: a real diagonal matrix acts symmetrically on Euclidean space. -/
#check (diagonal_toEuclideanLin_isSymmetric :
    ∀ (y : Fin n → ℝ),
    (Matrix.toEuclideanLin (diagonal y : Matrix (Fin n) (Fin n) ℝ)).IsSymmetric)

/- Helper for Theorem 7.1: the ordered conjugate `QOrdᵀ * diagonal xOrd * QOrd` acts
symmetrically on Euclidean space. -/
#check (conjugate_diagonal_toEuclideanLin_isSymmetric :
    ∀ (xOrd : Fin n → ℝ) (QOrd : Matrix (Fin n) (Fin n) ℝ),
    (Matrix.toEuclideanLin (QOrdᵀ * diagonal xOrd * QOrd : Matrix (Fin n) (Fin n) ℝ)).IsSymmetric)

/- Helper for Theorem 7.1: once the ordered conjugate commutes with `diagonal yOrd`, the
restriction of the ordered conjugate to any `yOrd`-eigenspace is a symmetric operator.
Private implementation in ReasLib/Analysis/Matrix/Spectrum.lean. -/

/- Helper for Theorem 7.1: after commuting the ordered conjugate with `diagonal yOrd`, one can
diagonalize the ordered conjugate separately on each finite-dimensional `yOrd`-eigenspace and
collect those block eigenbases into a simultaneous orthonormal eigenbasis.
Private implementation in ReasLib/Analysis/Matrix/Spectrum.lean. -/

/- Helper for Theorem 7.1: commuting the ordered conjugate with `diagonal yOrd` forces every
entry across different `yOrd`-values to vanish.
Private implementation in ReasLib/Analysis/Matrix/Fan.lean. -/

/- Helper for Theorem 7.1: the sigma-indexed simultaneous eigenbasis can be reindexed to a
`Fin n` common orthonormal eigenbasis while keeping track of the `yOrd` eigenspace label attached
to each coordinate. -/
#check (ordered_y_block_common_eigenbasis_fin :
    ∀ (xOrd yOrd : Fin n → ℝ) (QOrd : Matrix (Fin n) (Fin n) ℝ)
    (hComm : Commute (QOrdᵀ * diagonal xOrd * QOrd) (diagonal yOrd)),
    let C := Matrix.toEuclideanLin (QOrdᵀ * diagonal xOrd * QOrd : Matrix (Fin n) (Fin n) ℝ)
    let D := Matrix.toEuclideanLin (diagonal yOrd : Matrix (Fin n) (Fin n) ℝ)
    ∃ (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
      (z : Fin n → ℝ) (μidx : Fin n → Module.End.Eigenvalues D),
      (∀ i, D (b i) = ((μidx i : Module.End.Eigenvalues D) : ℝ) • b i) ∧
      ∀ i, C (b i) = z i • b i)

/- Helper for Theorem 7.1: conjugating a real diagonal matrix by a matrix satisfying
`Q * Qᵀ = 1` preserves its characteristic polynomial. -/
#check (orthogonal_conjugate_diagonal_charpoly_eq :
    ∀ (x : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q * Qᵀ = 1),
    (Qᵀ * diagonal x * Q : Matrix (Fin n) (Fin n) ℝ).charpoly = (diagonal x : Matrix (Fin n) (Fin n) ℝ).charpoly)

/- Helper for Theorem 7.1: any orthogonal diagonalization of the ordered conjugate
`QOrdᵀ * diagonal xOrd * QOrd` has the same diagonal multiset as `xOrd`. -/
#check (ordered_simultaneous_diagonal_multiset_eq :
    ∀ (xOrd z : Fin n → ℝ) (QOrd : Matrix (Fin n) (Fin n) ℝ)
    (hQOrd_left : QOrd * QOrdᵀ = 1)
    (S : Matrix.orthogonalGroup (Fin n) ℝ)
    (hDiag : (QOrdᵀ * diagonal xOrd * QOrd : Matrix (Fin n) (Fin n) ℝ) =
      (S : Matrix (Fin n) (Fin n) ℝ) * diagonal z * ((S : Matrix (Fin n) (Fin n) ℝ)ᵀ)),
    Multiset.map z Finset.univ.val = Multiset.map xOrd Finset.univ.val)

/- Helper for Theorem 7.1: a common orthonormal eigenbasis for two real matrices produces a
single orthogonal matrix that diagonalizes both matrices with the recorded eigenvalue lists. -/
#check (common_eigenbasis_orthogonal_diagonalization :
    ∀ (A B : Matrix (Fin n) (Fin n) ℝ)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (z μ : Fin n → ℝ)
    (hA : ∀ i, Matrix.toEuclideanLin A (b i) = z i • b i)
    (hB : ∀ i, Matrix.toEuclideanLin B (b i) = μ i • b i),
    ∃ S : Matrix.orthogonalGroup (Fin n) ℝ,
      A = (S : Matrix (Fin n) (Fin n) ℝ) * diagonal z * ((S : Matrix (Fin n) (Fin n) ℝ)ᵀ) ∧
      B = (S : Matrix (Fin n) (Fin n) ℝ) * diagonal μ * ((S : Matrix (Fin n) (Fin n) ℝ)ᵀ))

/- Helper for Theorem 7.1: once two matrices are diagonalized by the same orthogonal matrix,
their trace pairing is the dot product of the two diagonal lists. -/
#check (common_eigenbasis_trace_eq_dotProduct :
    ∀ (A B : Matrix (Fin n) (Fin n) ℝ)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (z μ : Fin n → ℝ)
    (hA : ∀ i, Matrix.toEuclideanLin A (b i) = z i • b i)
    (hB : ∀ i, Matrix.toEuclideanLin B (b i) = μ i • b i),
    trace (A * B) = dotProduct z μ)

/- Helper for Theorem 7.1: if `diagonal yOrd` is diagonalized by an orthogonal matrix `S` with
diagonal entries `μ`, then the `j`-th column of `S` is supported on the `yOrd`-fiber of `μ j`. -/
#check (ordered_common_diagonalizer_column_support_on_y_fiber :
    ∀ (yOrd μ : Fin n → ℝ)
    (S : Matrix.orthogonalGroup (Fin n) ℝ)
    (hDiagD : (diagonal yOrd : Matrix (Fin n) (Fin n) ℝ) = (S : Matrix (Fin n) (Fin n) ℝ) * diagonal μ * ((S : Matrix (Fin n) (Fin n) ℝ)ᵀ)),
    ∀ i j : Fin n, yOrd i ≠ μ j → (S : Matrix (Fin n) (Fin n) ℝ) i j = 0)

/- Helper for Theorem 7.1: two antitone finite tuples with the same multiset of entries agree
pointwise. -/
#check (antitone_eq_of_multiset_eq :
    ∀ {α : Type*} [LinearOrder α]
    {f g : Fin n → α}
    (hf : Antitone f) (hg : Antitone g)
    (hfg : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val),
    f = g)

/- Helper for Theorem 7.1: sorting a tuple in decreasing order recovers the unique antitone
representative of its multiset. -/
#check (sort_toDual_eq_of_antitone_multiset_eq :
    ∀ {α : Type*} [LinearOrder α]
    {f g : Fin n → α}
    (hg : Antitone g)
    (hfg : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val),
    f ∘ Tuple.sort (OrderDual.toDual ∘ f) = g)

/- Helper for Theorem 7.1: composing a finite tuple with a permutation preserves the multiset of
its entries. -/
#check (multiset_map_comp_perm :
    ∀ {α : Type*} (f : Fin n → α) (σ : Equiv.Perm (Fin n)),
    Multiset.map (f ∘ σ) Finset.univ.val = Multiset.map f Finset.univ.val)

/- Helper for Theorem 7.1: reindexing a common eigenbasis by the decreasing lexicographic order
of `(μ, z)` produces a common orthogonal diagonalizer whose `D`-diagonal is exactly `yOrd`, while
the `C`-diagonal is already antitone inside each equal-`yOrd` block. -/
#check (ordered_reindexed_common_diagonalization :
    ∀ (C D : Matrix (Fin n) (Fin n) ℝ)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (z μ yOrd : Fin n → ℝ)
    (hyOrd_antitone : Antitone yOrd)
    (hDb : ∀ i, Matrix.toEuclideanLin D (b i) = μ i • b i)
    (hCb : ∀ i, Matrix.toEuclideanLin C (b i) = z i • b i)
    (hμMultiset : Multiset.map μ Finset.univ.val = Multiset.map yOrd Finset.univ.val),
    ∃ (SOrd : Matrix.orthogonalGroup (Fin n) ℝ) (zOrd : Fin n → ℝ),
      C = (SOrd : Matrix (Fin n) (Fin n) ℝ) * diagonal zOrd * ((SOrd : Matrix (Fin n) (Fin n) ℝ)ᵀ) ∧
      D = (SOrd : Matrix (Fin n) (Fin n) ℝ) * diagonal yOrd * ((SOrd : Matrix (Fin n) (Fin n) ℝ)ᵀ) ∧
      Multiset.map zOrd Finset.univ.val = Multiset.map z Finset.univ.val ∧
      ∀ ⦃i j : Fin n⦄, i ≤ j → yOrd i = yOrd j → zOrd i ≥ zOrd j)

/- Helper for Theorem 7.1: the `0/1` indicator of a prefix in `Fin n` is antitone in the
ambient order. -/
#check (prefix_indicator_antitone :
    ∀ (m : Fin n),
    Antitone (fun i : Fin n => if i ≤ m then (1 : ℝ) else 0))

/- Helper for Theorem 7.1: a strict `yOrd` prefix projector commutes with any matrix whose
entries vanish across different `yOrd` fibers. -/
#check (strict_cut_prefix_projector_commutes_with_supported_matrix :
    ∀ (yOrd : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hyOrd_antitone : Antitone yOrd)
    (hSupport : ∀ i j : Fin n, yOrd i ≠ yOrd j → A i j = 0)
    (m : Fin n) (hm : (m : ℕ) + 1 < n)
    (hgapY : yOrd m > yOrd ⟨m.1 + 1, hm⟩),
    Commute (diagonal (fun i : Fin n => if i ≤ m then (1 : ℝ) else 0)) A)

/- Helper for Theorem 7.1: once the theorem-order common diagonalizer respects every strict
`yOrd` fiber, tracing against a strict prefix projector reads off the corresponding prefix sum of
`zOrd`. -/
#check (ordered_reindexed_common_diagonalizer_prefix_trace :
    ∀ (C : Matrix (Fin n) (Fin n) ℝ) (zOrd yOrd : Fin n → ℝ)
    (SOrd : Matrix.orthogonalGroup (Fin n) ℝ)
    (hDiagCOrd : C = (SOrd : Matrix (Fin n) (Fin n) ℝ) * diagonal zOrd * ((SOrd : Matrix (Fin n) (Fin n) ℝ)ᵀ))
    (hyOrd_antitone : Antitone yOrd)
    (hSupportOrd : ∀ i j : Fin n, yOrd i ≠ yOrd j → (SOrd : Matrix (Fin n) (Fin n) ℝ) i j = 0)
    (m : Fin n) (hm : (m : ℕ) + 1 < n)
    (hgapY : yOrd m > yOrd ⟨m.1 + 1, hm⟩),
    trace (C * diagonal (fun i : Fin n => if i ≤ m then (1 : ℝ) else 0)) =
      dotProduct zOrd (fun i => if i ≤ m then (1 : ℝ) else 0))

/- Helper for Theorem 7.1: if a prefix of `z` already attains the same pairing with the binary
prefix indicator as the decreasing rearrangement `x`, then no larger entry of `z` can sit past
that cut. -/
#check (prefix_sum_eq_of_antitone_multiset_eq_forces_no_cross_inversion :
    ∀ (x z : Fin n → ℝ)
    (hx : Antitone x)
    (hzx : Multiset.map z Finset.univ.val = Multiset.map x Finset.univ.val)
    (m : Fin n)
    (hPrefixEq :
      dotProduct z (fun i => if i ≤ m then (1 : ℝ) else 0) =
        dotProduct x (fun i => if i ≤ m then (1 : ℝ) else 0)),
    ∀ ⦃i j : Fin n⦄, i ≤ m → m < j → z i ≥ z j)

/- Helper for Theorem 7.1: blockwise monotonicity inside equal `y`-fibers, together with
strict-cut monotonicity across every strict `y`-gap, upgrades to global antitonicity. -/
#check (blockwise_and_strict_cut_antitone_implies_antitone :
    ∀ (y z : Fin n → ℝ)
    (hy : Antitone y)
    (hBlock : ∀ ⦃i j : Fin n⦄, i ≤ j → y i = y j → z i ≥ z j)
    (hCut :
      ∀ (m : Fin n) (hm : (m : ℕ) + 1 < n),
        y m > y ⟨m.1 + 1, hm⟩ →
          ∀ ⦃i j : Fin n⦄, i ≤ m → m < j → z i ≥ z j),
    Antitone z)

/- Helper for Theorem 7.1: strict-cut prefix equalities force the theorem-order diagonal
`zOrd` to equal the decreasing ordered spectrum `xOrd`. -/
#check (ordered_reindexed_diagonal_eq_xOrd_of_prefix_traces :
    ∀ (xOrd yOrd zOrd : Fin n → ℝ)
    (hxOrd_antitone : Antitone xOrd)
    (hyOrd_antitone : Antitone yOrd)
    (hZOrdMultiset : Multiset.map zOrd Finset.univ.val = Multiset.map xOrd Finset.univ.val)
    (hBlockAntitone : ∀ ⦃i j : Fin n⦄, i ≤ j → yOrd i = yOrd j → zOrd i ≥ zOrd j)
    (hPrefixEq :
      ∀ (m : Fin n) (hm : (m : ℕ) + 1 < n),
        yOrd m > yOrd ⟨m.1 + 1, hm⟩ →
          dotProduct zOrd (fun i => if i ≤ m then (1 : ℝ) else 0) =
            dotProduct xOrd (fun i => if i ≤ m then (1 : ℝ) else 0)),
    zOrd = xOrd)

/- Helper for Theorem 7.1: conjugating a reindexed matrix by the permutation matrix of the
reindexing permutation recovers the original matrix. -/
#check (permMatrix_conj_reindex :
    ∀ (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ),
    (σ.permMatrix ℝ) * Matrix.reindex σ σ A * ((σ.permMatrix ℝ)ᵀ) = A)

/- Helper for Theorem 7.1: conjugating a diagonal matrix by a permutation matrix reindexes the
diagonal entries by that permutation. -/
#check (permMatrix_conj_diagonal :
    ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ),
    (σ.permMatrix ℝ) * diagonal x * ((σ.permMatrix ℝ)ᵀ) = diagonal (x ∘ σ))

/- Helper for Theorem 7.1: permutation matrices are orthogonal over `ℝ`. -/
#check (permMatrix_mem_orthogonalGroup :
    ∀ (σ : Equiv.Perm (Fin n)),
    (σ.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.orthogonalGroup (Fin n) ℝ)

/- Helper for Theorem 7.1: an ordered common diagonalization of the reindexed relative conjugate
transports back to a theorem-coordinate common diagonalization of `X` and `Y`.
Private implementation in ReasLib/Analysis/Matrix/Fan.lean. -/

/- Helper for Theorem 7.1: once the ordered equality frontier is upgraded to the projector
commutation and block-diagonalization statements, it yields the theorem-level common orthogonal
diagonalization after transporting through the fixed reindexing permutation.
Private implementation in ReasLib/Analysis/Matrix/Fan.lean. -/

/- Helper for Theorem 7.1: a common orthogonal diagonalization with the ordered eigenvalue lists
forces equality in Fan's inequality.
Private implementation in ReasLib/Analysis/Matrix/Fan.lean. -/

/- Theorem 7.1: Fan's inequality for real symmetric matrices states that the trace pairing
`Tr(XY)` is bounded above by the Euclidean pairing of the ordered eigenvalue vectors
`λ(X)` and `λ(Y)`. -/
#check (fan_inequality_trace_le_dotProduct_eigenvalues :
    ∀ (X Y : symmetricMatrices n),
    let hX := X.property.isHermitian
    let hY := Y.property.isHermitian
    trace ((X : Matrix (Fin n) (Fin n) ℝ) * (Y : Matrix (Fin n) (Fin n) ℝ)) ≤ dotProduct hX.eigenvalues hY.eigenvalues)

/- Theorem 7.1: Equality in Fan's inequality holds exactly when the two symmetric matrices admit a common
orthogonal diagonalization whose diagonal entries are their ordered eigenvalue lists. -/
#check (fan_inequality_trace_eq_iff_exists_orthogonal_diagonalization :
    ∀ (X Y : symmetricMatrices n),
    let hX := X.property.isHermitian
    let hY := Y.property.isHermitian
    trace ((X : Matrix (Fin n) (Fin n) ℝ) * (Y : Matrix (Fin n) (Fin n) ℝ)) = dotProduct hX.eigenvalues hY.eigenvalues ↔
      ∃ V : orthogonalGroup (Fin n) ℝ,
        (X : Matrix (Fin n) (Fin n) ℝ) = (V : Matrix (Fin n) (Fin n) ℝ) * diagonal hX.eigenvalues * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ ∧
          (Y : Matrix (Fin n) (Fin n) ℝ) = (V : Matrix (Fin n) (Fin n) ℝ) * diagonal hY.eigenvalues * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ)

end

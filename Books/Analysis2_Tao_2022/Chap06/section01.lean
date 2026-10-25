module

public import ReasLib.LinearAlgebra.LinearMap
public import ReasLib.LinearAlgebra.Matrix.Representation
public import ReasLib.Analysis.Normed.LinearMap
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.FinCases

@[expose] public section

section Chap06
section Section01

section
variable (n : ℕ)

/- Definition 6.1 (Row vectors): an n-dimensional real row vector is a 1 × n matrix,
with the inherited pointwise addition, scalar multiplication, zero and additive inverse. -/
#check (Matrix (Fin 1) (Fin n) ℝ : Type)

end

/-- Lemma 6.1: `ℝ^n` is a vector space over `ℝ`; for all `x y z : Fin n → ℝ` and
`c d : ℝ`, vector addition is commutative and associative, `0` is an additive
identity, `-x` is an additive inverse, scalar multiplication is associative,
distributes over vector and scalar addition, and `1` acts as the identity
scalar. -/
lemma rowVector_real_vector_space_identities (n : ℕ) :
    ∀ x y z : Fin n → ℝ, ∀ c d : ℝ,
      x + y = y + x ∧
        (x + y) + z = x + (y + z) ∧
          x + 0 = x ∧
            0 + x = x ∧
              x + (-x) = 0 ∧
                (-x) + x = 0 ∧
                  (c * d) • x = c • (d • x) ∧
                    c • (x + y) = c • x + c • y ∧
                      (c + d) • x = c • x + d • x ∧
                        (1 : ℝ) • x = x := by
  intro x y z c d
  exact ⟨add_comm x y, add_assoc x y z, add_zero x, zero_add x,
    add_neg_cancel x, neg_add_cancel x, mul_smul c d x, smul_add c x y,
    add_smul c d x, one_smul ℝ x⟩

section
variable (n : ℕ)

/- An n-dimensional real column vector is an n × 1 matrix. -/
#check (Matrix (Fin n) (Fin 1) ℝ : Type)

/- Definition 6.2 (Transpose): transposition swaps row and column coordinates;
every column vector is the transpose of a row vector. -/
#check (Matrix.transpose : Matrix (Fin 1) (Fin n) ℝ → Matrix (Fin n) (Fin 1) ℝ)
#check (Matrix.transpose_apply : ∀ (x : Matrix (Fin 1) (Fin n) ℝ) (i : Fin n)
  (j : Fin 1), Matrix.transpose x i j = x j i)
#check ((Matrix.transposeLinearEquiv (Fin 1) (Fin n) ℝ ℝ).surjective :
  ∀ y : Matrix (Fin n) (Fin 1) ℝ,
    ∃ x : Matrix (Fin 1) (Fin n) ℝ, Matrix.transpose x = y)

variable (j : Fin n)

/- Definition 6.3 (Standard basis vectors of ℝ^n): the j-th elementary row has
entry 1 at coordinate j and 0 elsewhere. -/
#check (Matrix.single (0 : Fin 1) j (1 : ℝ) : Matrix (Fin 1) (Fin n) ℝ)
#check (Matrix.single_apply (0 : Fin 1) j (1 : ℝ) : ∀ (i : Fin 1) (k : Fin n),
  Matrix.single (0 : Fin 1) j (1 : ℝ) i k = if 0 = i ∧ j = k then 1 else 0)

end

/-- Every row vector in `ℝ^n` is the sum of its coordinates times the standard
basis row vectors. -/
theorem rowVector_eq_sum_standardBasisRowVector (n : ℕ) (x : Matrix (Fin 1) (Fin n) ℝ) :
    x = ∑ j : Fin n, (x 0 j) • Matrix.single 0 j 1 := by
  ext r i
  fin_cases r
  simp [Matrix.sum_apply, Matrix.single, eq_comm]

/-- The transpose of a row vector is the corresponding linear combination of
the transposed standard basis vectors. -/
theorem rowVectorTranspose_eq_sum_standardBasisTranspose (n : ℕ) (x : Matrix (Fin 1) (Fin n) ℝ) :
    Matrix.transpose x =
      ∑ j : Fin n, (x 0 j) • Matrix.transpose (Matrix.single 0 j 1) := by
  simpa [Matrix.transpose_sum] using
    congrArg Matrix.transpose (rowVector_eq_sum_standardBasisRowVector n x)

section
variable {n m : ℕ} (T : (Fin n → ℝ) → (Fin m → ℝ))

/- Definition 6.4 (Linear transformation): a function is linear precisely when
it preserves addition and real scalar multiplication. The constructor and the two
projections give both directions of this characterization. -/
#check (IsLinearMap ℝ T : Prop)
#check (IsLinearMap.mk :
  (∀ x y : Fin n → ℝ, T (x + y) = T x + T y) →
  (∀ (c : ℝ) (x : Fin n → ℝ), T (c • x) = c • T x) → IsLinearMap ℝ T)
#check (IsLinearMap.map_add : IsLinearMap ℝ T →
  ∀ x y : Fin n → ℝ, T (x + y) = T x + T y)
#check (IsLinearMap.map_smul : IsLinearMap ℝ T →
  ∀ (c : ℝ) (x : Fin n → ℝ), T (c • x) = c • T x)
#check (IsLinearMap.mk' T : IsLinearMap ℝ T → (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
#check (IsLinearMap.mk'_apply : ∀ (hT : IsLinearMap ℝ T) (x : Fin n → ℝ),
  IsLinearMap.mk' T hT x = T x)

end

section
universe uS
variable (S : Type uS) (m n : ℕ+)

/- Definition 6.5 (Matrices): an m × n matrix over S is a family indexed by
Fin m and Fin n, for positive natural dimensions m and n. -/
#check (Matrix (Fin m) (Fin n) S : Type uS)

end

section
variable {m n p : ℕ}

/- Definition 6.6 (Matrix product): rectangular real matrix multiplication has
entries given by the sum over the shared index. For p = 1 this is
matrix-column-vector multiplication. -/
#check (HMul.hMul : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin n) (Fin p) ℝ →
  Matrix (Fin m) (Fin p) ℝ)
variable (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
  (x : Matrix (Fin n) (Fin 1) ℝ) (i : Fin m) (k : Fin p)

#check (Matrix.mul_apply :
  (A * B) i k = ∑ j : Fin n, A i j * B j k)
#check (Matrix.mul_apply :
  (A * x) i 0 = ∑ j : Fin n, A i j * x j 0)

/- Lemma 6.2: a real linear transformation has a unique representing matrix,
with no restriction on the natural dimensions. -/
#check (IsLinearMap.existsUnique_matrix :
  ∀ (T : (Fin n → ℝ) → (Fin m → ℝ)) (_hT : IsLinearMap ℝ T),
    ∃! A : Matrix (Fin m) (Fin n) ℝ, ∀ x : Fin n → ℝ, T x = Matrix.mulVec A x)

end

section
variable {𝔽 : Type*} [Field 𝔽] {m n p : ℕ}

/- Lemma 6.3: left multiplication respects matrix multiplication and composition.
The canonical equation is the symmetric form of L_A ∘ L_B = L_{AB}. -/
#check (Matrix.mulVecLin_mul : ∀ (A : Matrix (Fin m) (Fin n) 𝔽)
  (B : Matrix (Fin n) (Fin p) 𝔽),
  Matrix.mulVecLin (A * B) = (Matrix.mulVecLin A).comp (Matrix.mulVecLin B))

end

/- Proposition 6.1: the map on ℝ³ given by multiplication by 5 is linear. -/
#check (IsLinearMap.isLinearMap_smul (5 : ℝ) :
  IsLinearMap ℝ (fun x : Fin 3 → ℝ => (5 : ℝ) • x))

/-- Proposition 6.2: let `T₂ : ℝ² → ℝ²` be the map that rotates each vector
about the origin by angle `π/2` counterclockwise, i.e. `T₂(x₁, x₂) = (-x₂, x₁)`.
Then `T₂` is a linear transformation. -/
theorem t2_rotatePiOverTwo_isLinearTransformation :
    IsLinearMap ℝ (fun x : Fin 2 → ℝ => ![-x 1, x 0]) := by
  constructor
  · intro x y
    ext i
    fin_cases i <;> simp [add_comm]
  · intro c x
    ext i
    fin_cases i <;> simp

/-- Proposition 6.3: define `T₃ : ℝ³ → ℝ²` by `T₃(x, y, z) = (x, y)`.
Then `T₃` is a linear transformation, i.e. for all `u v : ℝ³` and `c : ℝ`,
`T₃ (u + v) = T₃ u + T₃ v` and `T₃ (c • u) = c • T₃ u`. -/
theorem t3_dropThirdCoordinate_isLinearTransformation :
    IsLinearMap ℝ (fun x : Fin 3 → ℝ => ![x 0, x 1]) := by
  constructor
  · intro x y
    ext i
    fin_cases i <;> simp
  · intro c x
    ext i
    fin_cases i <;> simp

/-- Proposition 6.4: define `T₄ : ℝ² → ℝ³` by `T₄(x, y) = (x, y, 0)`.
Then `T₄` is a linear transformation, i.e. for all `u v : ℝ²` and `c : ℝ`,
`T₄ (u + v) = T₄ u + T₄ v` and `T₄ (c • u) = c • T₄ u`. -/
theorem t4_embedInThreeSpace_isLinearTransformation :
    IsLinearMap ℝ (fun x : Fin 2 → ℝ => ![x 0, x 1, 0]) := by
  constructor
  · intro x y
    ext i
    fin_cases i <;> simp
  · intro c x
    ext i
    fin_cases i <;> simp

section
variable (n : ℕ)

/- Proposition 6.5: the identity on ℝ^n is linear. -/
#check ((LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)).isLinear :
  IsLinearMap ℝ (fun x : Fin n → ℝ => x))

end

section
variable {p n m : ℕ}

/- Proposition 6.6: the composite T after S of two real linear transformations
is a linear transformation. -/
#check (IsLinearMap.comp : ∀ (T : (Fin n → ℝ) → (Fin m → ℝ))
  (S : (Fin p → ℝ) → (Fin n → ℝ))
  (_hT : IsLinearMap ℝ T) (_hS : IsLinearMap ℝ S),
  IsLinearMap ℝ (fun x : Fin p → ℝ => T (S x)))

/- Proposition 6.7: every linear map between these Euclidean spaces admits a
strictly positive norm bound for all inputs and is continuous. -/
#check (LinearMap.exists_pos_bound_and_continuous :
  ∀ T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m),
  ∃ M > 0, (∀ x : EuclideanSpace ℝ (Fin n), ‖T x‖ ≤ M * ‖x‖) ∧
    Continuous (fun x : EuclideanSpace ℝ (Fin n) => T x))

end

end Section01
end Chap06

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.MixedInteger

public import Mathlib.LinearAlgebra.Matrix.DotProduct

public import Mathlib.LinearAlgebra.Matrix.ToLin

public import Mathlib.LinearAlgebra.Matrix.Integer

public import Mathlib.LinearAlgebra.FreeModule.Int

public import Mathlib.Data.Matrix.ColumnRowPartitioned

public import Mathlib.Data.Rat.Cast.CharZero

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.EuclideanDomain.Int

/-!
# Integer solutions of rational linear systems

The integer Farkas lemma characterizes when a rational system `Ax = b` has no
integer solution. Infeasibility is equivalent to the existence of a real row
multiplier `u` for which `uA` is integral and `u · b` is nonintegral. The proof
clears denominators simultaneously in the matrix and right-hand side and uses
Hermite normal form to study the resulting integer system.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 1.5.
-/

open scoped Matrix IntegerVectorNotation

@[expose] public section

namespace RationalLinearSystem

variable {m n : ℕ}

/-- The integer vectors solving the rational linear system `A *ᵥ (fun j ↦ (x j : ℚ)) = b`. -/
def integerSolutionSet
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) : Set (Fin n → ℤ) :=
  {x | A *ᵥ (fun j ↦ (x j : ℚ)) = b}

/-- Membership in `integerSolutionSet A b` is exactly the equation
`A *ᵥ (fun j ↦ (x j : ℚ)) = b`. -/
theorem mem_integerSolutionSet_iff
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (x : Fin n → ℤ) :
    x ∈ integerSolutionSet A b ↔ A *ᵥ (fun j ↦ (x j : ℚ)) = b := by
  rfl

/-- Integer feasibility of a rational linear system is nonemptiness of its integer solution set. -/
def hasIntegerSolution
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) : Prop :=
  (integerSolutionSet A b).Nonempty

/-- `hasIntegerSolution A b` is equivalent to existence of an integer vector satisfying the
rational matrix-vector equation `A *ᵥ (fun j ↦ (x j : ℚ)) = b`. -/
theorem hasIntegerSolution_iff
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    hasIntegerSolution A b ↔ ∃ x : Fin n → ℤ, A *ᵥ (fun j ↦ (x j : ℚ)) = b := by
  constructor
  · intro h
    rcases h with ⟨x, hx⟩
    exact ⟨x, (mem_integerSolutionSet_iff A b x).mp hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, (mem_integerSolutionSet_iff A b x).mpr hx⟩

/-- Two rational systems have the same integer solution set when they satisfy the same solving
equation on every integer vector. -/
theorem integerSolutionSet_ext
    {m' : ℕ}
    {A : Matrix (Fin m) (Fin n) ℚ}
    {b : Fin m → ℚ}
    {A₁ : Matrix (Fin m') (Fin n) ℚ}
    {b₁ : Fin m' → ℚ}
    (h :
      ∀ x : Fin n → ℤ,
        A *ᵥ (fun j ↦ (x j : ℚ)) = b ↔
          A₁ *ᵥ (fun j ↦ (x j : ℚ)) = b₁) :
    integerSolutionSet A b = integerSolutionSet A₁ b₁ := by
  ext x
  simp [integerSolutionSet, h x]

/-- Equality of integer solution sets gives the corresponding equivalence of integer feasibility. -/
theorem hasIntegerSolution_congr
    {m' : ℕ}
    {A : Matrix (Fin m) (Fin n) ℚ}
    {b : Fin m → ℚ}
    {A₁ : Matrix (Fin m') (Fin n) ℚ}
    {b₁ : Fin m' → ℚ}
    (h : integerSolutionSet A b = integerSolutionSet A₁ b₁) :
    hasIntegerSolution A b ↔ hasIntegerSolution A₁ b₁ := by
  simp [hasIntegerSolution, h]


/-- Multiplication by a head block with a zero tail depends only on head coordinates. -/
lemma appendZeroBlock_mulVec_head
    {R : Type*} [CommSemiring R]
    (D : Matrix (Fin m) (Fin m) R)
    (x : Fin (m + p) → R) :
    (fun i ↦ Fin.append (D i) (0 : Fin p → R)) *ᵥ x =
      D *ᵥ (fun j ↦ x (Fin.castAdd p j)) := by
  -- Split the finite sum into the head and tail blocks; every tail summand vanishes.
  ext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add]

/-- Mapping coefficients across a ring homomorphism preserves a matrix with a zero tail block. -/
lemma map_appendZeroBlock
    {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S)
    (D : Matrix (Fin m) (Fin m) R) :
    Matrix.map (fun i ↦ Fin.append (D i) (0 : Fin p → R)) f =
      fun i ↦ Fin.append ((D.map f) i) (0 : Fin p → S) := by
  -- Check the mapped entries separately on the head and tail summands.
  ext i j
  change f (Fin.append (D i) (0 : Fin p → R) j) =
    Fin.append (fun k ↦ f (D i k)) (0 : Fin p → S) j
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
  · simp only [Fin.append_left]
  · simp only [Fin.append_right, Pi.zero_apply, map_zero]

/-- An invertible head block uniquely determines the head of every solution of the associated block system. -/
lemma blockSolution_head_eq
    (A : Matrix (Fin m) (Fin (m + p)) ℚ)
    (D : Matrix (Fin m) (Fin m) ℚ)
    [Invertible D]
    (hA : A = fun i ↦ Fin.append (D i) (0 : Fin p → ℚ))
    (b ybar : Fin m → ℚ)
    (hybar : D *ᵥ ybar = b)
    (x : Fin (m + p) → ℚ)
    (hx : A *ᵥ x = b) :
    (fun i ↦ x (Fin.castAdd p i)) = ybar := by
  -- Normalize the block equation, then cancel the invertible matrix `D`.
  apply Matrix.mulVec_injective_of_invertible D
  calc
    D *ᵥ (fun i ↦ x (Fin.castAdd p i)) = A *ᵥ x := by
      rw [hA, appendZeroBlock_mulVec_head]
    _ = b := hx
    _ = D *ᵥ ybar := hybar.symm

/-- After casting a block system to `ℝ`, invertibility forces each solution head to equal the cast of the rational solution. -/
lemma realBlockSolution_head_eq
    (A : Matrix (Fin m) (Fin (m + p)) ℚ)
    (D : Matrix (Fin m) (Fin m) ℚ)
    [Invertible D]
    (hA : A = fun i ↦ Fin.append (D i) (0 : Fin p → ℚ))
    (b ybar : Fin m → ℚ)
    (hybar : D *ᵥ ybar = b)
    (x : Fin (m + p) → ℝ)
    (hx : (A.map (Rat.castHom ℝ)) *ᵥ x = fun i ↦ (b i : ℝ)) :
    (fun i ↦ x (Fin.castAdd p i)) = fun i ↦ (ybar i : ℝ) := by
  -- Mapping the canonical inverse supplies precisely the invertibility needed over `ℝ`.
  -- Local instance justification (proof-local temporary data): mapped inverse is needed only for this coefficient homomorphism.
  letI : Invertible (D.map (Rat.castHom ℝ)) :=
    Invertible.map (Rat.castHom ℝ).mapMatrix D
  have hblock :
      A.map (Rat.castHom ℝ) =
        fun i ↦ Fin.append ((D.map (Rat.castHom ℝ)) i) (0 : Fin p → ℝ) := by
    -- Cast each entry of the rational block presentation.
    rw [hA]
    exact map_appendZeroBlock (Rat.castHom ℝ) D
  have hybarReal :
      D.map (Rat.castHom ℝ) *ᵥ (fun i ↦ (ybar i : ℝ)) = fun i ↦ (b i : ℝ) := by
    -- Apply the coefficient homomorphism pointwise to `hybar`.
    funext i
    calc
      (D.map (Rat.castHom ℝ) *ᵥ (fun i ↦ (ybar i : ℝ))) i =
          (Rat.castHom ℝ) ((D *ᵥ ybar) i) := by
            simpa [Function.comp_def] using
              (RingHom.map_mulVec (Rat.castHom ℝ) D ybar i).symm
      _ = (Rat.castHom ℝ) (b i) := congrArg (Rat.castHom ℝ) (congrFun hybar i)
      _ = (b i : ℝ) := rfl
  -- Normalize the real block equation and cancel the mapped invertible head block.
  apply Matrix.mulVec_injective_of_invertible (D.map (Rat.castHom ℝ))
  calc
    D.map (Rat.castHom ℝ) *ᵥ (fun i ↦ x (Fin.castAdd p i)) =
        A.map (Rat.castHom ℝ) *ᵥ x := by
          rw [hblock, appendZeroBlock_mulVec_head]
    _ = (fun i ↦ (b i : ℝ)) := hx
    _ = D.map (Rat.castHom ℝ) *ᵥ (fun i ↦ (ybar i : ℝ)) := hybarReal.symm

/-- For a block matrix with invertible head, the real solution set consists of the cast head followed by an arbitrary real tail. -/
theorem realSolutionSet_eq_range_append
    (A : Matrix (Fin m) (Fin (m + p)) ℚ)
    (D : Matrix (Fin m) (Fin m) ℚ)
    [Invertible D]
    (hA : A = fun i ↦ Fin.append (D i) (0 : Fin p → ℚ))
    (b ybar : Fin m → ℚ)
    (hybar : D *ᵥ ybar = b) :
    {x : Fin (m + p) → ℝ | (A.map (Rat.castHom ℝ)) *ᵥ x = fun i ↦ (b i : ℝ)} =
      Set.range (fun k : Fin p → ℝ ↦ Fin.append (fun i ↦ (ybar i : ℝ)) k) := by
  -- Compare membership pointwise: uniqueness fixes the head and leaves the tail arbitrary.
  ext x
  constructor
  · intro hx
    have hhead := realBlockSolution_head_eq A D hA b ybar hybar x hx
    refine ⟨fun j ↦ x (Fin.natAdd m j), ?_⟩
    calc
      Fin.append (fun i ↦ (ybar i : ℝ)) (fun j ↦ x (Fin.natAdd m j)) =
          Fin.append (fun i ↦ x (Fin.castAdd p i)) (fun j ↦ x (Fin.natAdd m j)) := by
            rw [hhead]
      _ = x := Fin.append_castAdd_natAdd
  · rintro ⟨k, rfl⟩
    have hybarReal :
        D.map (Rat.castHom ℝ) *ᵥ (fun i ↦ (ybar i : ℝ)) = fun i ↦ (b i : ℝ) := by
      -- Cast the rational head equation before restoring the zero tail block.
      funext i
      calc
        (D.map (Rat.castHom ℝ) *ᵥ (fun i ↦ (ybar i : ℝ))) i =
            (Rat.castHom ℝ) ((D *ᵥ ybar) i) := by
              simpa [Function.comp_def] using
                (RingHom.map_mulVec (Rat.castHom ℝ) D ybar i).symm
        _ = (Rat.castHom ℝ) (b i) := congrArg (Rat.castHom ℝ) (congrFun hybar i)
        _ = (b i : ℝ) := rfl
    rw [hA]
    calc
      (Matrix.map (fun i ↦ Fin.append (D i) (0 : Fin p → ℚ)) (Rat.castHom ℝ)) *ᵥ
          Fin.append (fun i ↦ (ybar i : ℝ)) k =
          D.map (Rat.castHom ℝ) *ᵥ (fun i ↦ (ybar i : ℝ)) := by
            rw [map_appendZeroBlock]
            simpa only [Fin.append_left] using
              appendZeroBlock_mulVec_head
                (D := D.map (Rat.castHom ℝ))
                (x := Fin.append (fun i ↦ (ybar i : ℝ)) k)
      _ = (fun i ↦ (b i : ℝ)) := hybarReal

/-- A block system has an integer solution exactly when its rational head solution is integral. -/
theorem hasIntegerSolution_iff_headSolution_integral
    (A : Matrix (Fin m) (Fin (m + p)) ℚ)
    (D : Matrix (Fin m) (Fin m) ℚ)
    [Invertible D]
    (hA : A = fun i ↦ Fin.append (D i) (0 : Fin p → ℚ))
    (b ybar : Fin m → ℚ)
    (hybar : D *ᵥ ybar = b) :
    hasIntegerSolution A b ↔ ∃ zbar : Fin m → ℤ, (fun i ↦ (zbar i : ℚ)) = ybar := by
  -- Expand feasibility and use head uniqueness in the forward direction.
  rw [hasIntegerSolution_iff]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun i ↦ x (Fin.castAdd p i), ?_⟩
    exact blockSolution_head_eq A D hA b ybar hybar (fun j ↦ (x j : ℚ)) hx
  · rintro ⟨zbar, hzbar⟩
    -- Append a zero tail; block normalization reduces its equation to `hybar`.
    refine ⟨Fin.append zbar (0 : Fin p → ℤ), ?_⟩
    rw [hA, appendZeroBlock_mulVec_head]
    simpa only [Fin.append_left, hzbar] using hybar

/-- When the head solution is represented by an integer vector, integer solutions are exactly its appendings with arbitrary tails. -/
theorem integerSolutionSet_eq_range_append
    (A : Matrix (Fin m) (Fin (m + p)) ℚ)
    (D : Matrix (Fin m) (Fin m) ℚ)
    [Invertible D]
    (hA : A = fun i ↦ Fin.append (D i) (0 : Fin p → ℚ))
    (b ybar : Fin m → ℚ)
    (hybar : D *ᵥ ybar = b)
    (zbar : Fin m → ℤ)
    (hzbar : (fun i ↦ (zbar i : ℚ)) = ybar) :
    integerSolutionSet A b = Set.range (fun k : Fin p → ℤ ↦ Fin.append zbar k) := by
  -- Compare membership pointwise, identifying the head by invertibility and retaining the tail.
  ext x
  rw [mem_integerSolutionSet_iff]
  constructor
  · intro hx
    have hheadQ :
        (fun i ↦ (x (Fin.castAdd p i) : ℚ)) = ybar :=
      blockSolution_head_eq A D hA b ybar hybar (fun j ↦ (x j : ℚ)) hx
    have hhead : (fun i ↦ x (Fin.castAdd p i)) = zbar := by
      -- Injectivity of the integer cast turns the rational head equality into an integer one.
      funext i
      exact_mod_cast congrFun (hheadQ.trans hzbar.symm) i
    refine ⟨fun j ↦ x (Fin.natAdd m j), ?_⟩
    calc
      Fin.append zbar (fun j ↦ x (Fin.natAdd m j)) =
          Fin.append (fun i ↦ x (Fin.castAdd p i)) (fun j ↦ x (Fin.natAdd m j)) := by
            rw [hhead]
      _ = x := Fin.append_castAdd_natAdd
  · rintro ⟨k, rfl⟩
    -- Every appended tail solves the system because the zero block annihilates it.
    rw [hA, appendZeroBlock_mulVec_head]
    simpa only [Fin.append_left, hzbar] using hybar


/-- Casting an integer matrix-vector product to `ℚ` agrees with multiplying the cast
matrix by the cast vector. -/
lemma cast_mulVec_eq_map_mulVec
    (U : Matrix (Fin n) (Fin n) ℤ)
    (y : Fin n → ℤ) :
    (fun j ↦ ((U *ᵥ y) j : ℚ)) =
      U.map (Int.castRingHom ℚ) *ᵥ (fun j ↦ (y j : ℚ)) := by
  ext j
  simpa [Function.comp_def] using (RingHom.map_mulVec (Int.castRingHom ℚ) U y j)

/-- A solution of `H *ᵥ y = b₁` induces a solution of the factored system after
applying an integer matrix `U` satisfying `H = A₁ * U`. -/
lemma cleanedSystem_solution_of_transformedSolution
    (A₁ : Matrix (Fin m') (Fin n) ℚ)
    (b₁ : Fin m' → ℚ)
    (U : Matrix (Fin n) (Fin n) ℤ)
    (H : Matrix (Fin m') (Fin n) ℚ)
    (hH : H = A₁ * U.map (Int.castRingHom ℚ))
    (y : Fin n → ℤ)
    (hy : H *ᵥ (fun j ↦ (y j : ℚ)) = b₁) :
    A₁ *ᵥ (fun j ↦ ((U *ᵥ y) j : ℚ)) = b₁ := by
  calc
    A₁ *ᵥ (fun j ↦ ((U *ᵥ y) j : ℚ))
      = A₁ *ᵥ (U.map (Int.castRingHom ℚ) *ᵥ (fun j ↦ (y j : ℚ))) := by
          rw [cast_mulVec_eq_map_mulVec]
    _ = (A₁ * U.map (Int.castRingHom ℚ)) *ᵥ (fun j ↦ (y j : ℚ)) := by
          rw [← Matrix.mulVec_mulVec]
    _ = H *ᵥ (fun j ↦ (y j : ℚ)) := by
          rw [hH]
    _ = b₁ := hy

/-- An integer matrix equation follows from its equation after casting coefficients
and values to `ℚ`. -/
lemma integerSolution_of_castedIntegerSolution
    (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ)
    (x : Fin n → ℤ)
    (hx :
      (A.map (Int.castRingHom ℚ)) *ᵥ (fun j ↦ (x j : ℚ)) =
        fun i ↦ (b i : ℚ)) :
    A *ᵥ x = b := by
  ext i
  have hcast :
      (((A *ᵥ x) i : ℤ) : ℚ) = (b i : ℚ) := by
    have hi := congrArg (fun v ↦ v i) hx
    exact (RingHom.map_mulVec (Int.castRingHom ℚ) A x i).trans hi
  exact Int.cast_injective hcast

/-- If a cleaned rational system has the same integer solution set as an integer
system and factors through `U`, every transformed solution transports to the
original integer equation. -/
theorem hnfSolution_transport
    (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ)
    (A₁ : Matrix (Fin m') (Fin n) ℚ)
    (b₁ : Fin m' → ℚ)
    (hcleanup :
      integerSolutionSet A₁ b₁ =
        integerSolutionSet (A.map (Int.castRingHom ℚ)) (fun i ↦ (b i : ℚ)))
    (U : Matrix (Fin n) (Fin n) ℤ)
    (H : Matrix (Fin m') (Fin n) ℚ)
    (hH : H = A₁ * U.map (Int.castRingHom ℚ))
    (ybar : Fin n → ℤ)
    (hybar : H *ᵥ (fun j ↦ (ybar j : ℚ)) = b₁) :
    A *ᵥ (U *ᵥ ybar) = b := by
  have hclean :
      A₁ *ᵥ (fun j ↦ (((U *ᵥ ybar) j : ℤ) : ℚ)) = b₁ := by
    exact cleanedSystem_solution_of_transformedSolution A₁ b₁ U H hH ybar hybar
  have hmemClean : U *ᵥ ybar ∈ integerSolutionSet A₁ b₁ := by
    exact (mem_integerSolutionSet_iff A₁ b₁ (U *ᵥ ybar)).2 hclean
  have hmemOriginal :
      U *ᵥ ybar ∈
        integerSolutionSet (A.map (Int.castRingHom ℚ)) (fun i ↦ (b i : ℚ)) := by
    rw [← hcleanup]
    exact hmemClean
  have hcast :
      (A.map (Int.castRingHom ℚ)) *ᵥ
          (fun j ↦ (((U *ᵥ ybar) j : ℤ) : ℚ)) =
        fun i ↦ (b i : ℚ) := by
    exact (mem_integerSolutionSet_iff
      (A.map (Int.castRingHom ℚ)) (fun i ↦ (b i : ℚ)) (U *ᵥ ybar)).1 hmemOriginal
  exact integerSolution_of_castedIntegerSolution A b (U *ᵥ ybar) hcast

/-- Infeasibility over integer vectors transfers between rational systems with equal
integer solution sets. -/
theorem equivalentCleanedSystem_infeasible
    (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ)
    (A₁ : Matrix (Fin m') (Fin n) ℚ)
    (b₁ : Fin m' → ℚ)
    (hcleanup :
      integerSolutionSet A₁ b₁ =
        integerSolutionSet (A.map (Int.castRingHom ℚ)) (fun i ↦ (b i : ℚ)))
    (h_infeasible : ¬ hasIntegerSolution A₁ b₁) :
    ¬ hasIntegerSolution (A.map (Int.castRingHom ℚ)) (fun i ↦ (b i : ℚ)) := by
  intro horig
  exact h_infeasible ((hasIntegerSolution_congr hcleanup).mpr horig)


/-- An integer quotient is
an integer rational exactly when its denominator divides its numerator. -/
private lemma ratQuotient_mem_intCastRange_iff (z d : ℤ) (hd : d ≠ 0) :
    (z : ℚ) / (d : ℚ) ∈ Set.range (Int.cast : ℤ → ℚ) ↔ d ∣ z := by
  -- Express membership in the cast range by the canonical denominator-one criterion.
  constructor
  · rintro ⟨k, hk⟩
    have hden : ((z : ℚ) / (d : ℚ)).den = 1 := by
      rw [← hk]
      exact Rat.den_intCast k
    exact (Rat.den_div_intCast_eq_one_iff z d hd).mp hden
  · intro hdiv
    have hden : ((z : ℚ) / (d : ℚ)).den = 1 :=
      (Rat.den_div_intCast_eq_one_iff z d hd).mpr hdiv
    refine ⟨((z : ℚ) / (d : ℚ)).num, ?_⟩
    exact (Rat.den_eq_one_iff _).mp hden

/-- The coefficients of an
integer linear functional in the standard basis compute its rational extension by dot product. -/
private lemma integerLinearMapRatio_dotProduct
    (L : (Fin m → ℤ) →ₗ[ℤ] ℤ) (d : ℤ) (x : Fin m → ℤ) :
    (fun j ↦ (L (Pi.single j 1) : ℚ) / (d : ℚ)) ⬝ᵥ (fun j ↦ (x j : ℚ)) =
      (L x : ℚ) / (d : ℚ) := by
  -- Expand the functional in the standard basis, then collect the common denominator.
  rw [LinearMap.pi_apply_eq_sum_univ]
  simp only [dotProduct, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hbasis : (fun k : Fin m ↦ if j = k then (1 : ℤ) else 0) = Pi.single j 1 := by
    funext k
    by_cases hkj : k = j
    · subst k
      rw [Pi.single_eq_same]
      simp
    · rw [Pi.single_eq_of_ne hkj]
      simp [Ne.symm hkj]
  have hL : L (Pi.single j 1) = L (fun k ↦ if j = k then 1 else 0) :=
    congrArg L hbasis.symm
  rw [hL]
  ring

/-- Smith coordinates
characterize membership in an integer submodule. -/
private lemma mem_submodule_iff_smithNormalFormCoordinates
    (N : Submodule ℤ (Fin m → ℤ)) (r : ℕ)
    (snf : Module.Basis.SmithNormalForm N (Fin m) r) (x : Fin m → ℤ) :
    x ∈ N ↔
      (∀ i, i ∉ Set.range snf.f → snf.bM.repr x i = 0) ∧
        ∀ k, snf.a k ∣ snf.bM.repr x (snf.f k) := by
  classical
  -- Necessity follows from the two coordinate formulas supplied by Smith normal form.
  constructor
  · intro hx
    constructor
    · intro i hi
      exact snf.repr_eq_zero_of_notMem_range ⟨x, hx⟩ hi
    · intro k
      refine ⟨snf.bN.repr ⟨x, hx⟩ k, ?_⟩
      calc
        snf.bM.repr x (snf.f k) =
            snf.bN.repr (snf.a k • ⟨x, hx⟩) k :=
          snf.repr_apply_embedding_eq_repr_smul ⟨x, hx⟩
        _ = snf.a k * snf.bN.repr ⟨x, hx⟩ k := by
          rw [map_smul]
          rfl
  · rintro ⟨houtside, hdiv⟩
    choose c hc' using hdiv
    have hbasis (k : Fin r) :
        snf.bM.repr (snf.bN k : Fin m → ℤ) =
          snf.a k • Finsupp.single (snf.f k) 1 := by
      rw [snf.snf, map_smul, snf.bM.repr_self]
    -- Reconstruct the vector from the divisible Smith coordinates.
    refine snf.bN.mem_submodule_iff'.mpr ⟨c, ?_⟩
    apply snf.bM.repr.injective
    ext i
    by_cases hi : i ∈ Set.range snf.f
    · rcases hi with ⟨k, rfl⟩
      rw [map_sum]
      simp_rw [map_smul, hbasis]
      simp only [Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul,
        Finsupp.single_apply]
      simpa [mul_comm] using hc' k
    · rw [houtside i hi]
      rw [map_sum]
      simp_rw [map_smul, hbasis]
      simp only [Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul]
      symm
      apply Finset.sum_eq_zero
      intro k hk'
      have hne : snf.f k ≠ i := by
        intro hki
        exact hi ⟨k, hki⟩
      simp [hne]

/-- A vector outside an
integer submodule is separated from it by a rational dot-product functional modulo `ℤ`. -/
private lemma exists_rationalDotProduct_separator
    (N : Submodule ℤ (Fin m → ℤ)) (c : Fin m → ℤ) (hc : c ∉ N) :
    ∃ v : Fin m → ℚ,
      (∀ y : Fin m → ℤ, y ∈ N →
        v ⬝ᵥ (fun i ↦ (y i : ℚ)) ∈ Set.range (Int.cast : ℤ → ℚ)) ∧
      v ⬝ᵥ (fun i ↦ (c i : ℚ)) ∉ Set.range (Int.cast : ℤ → ℚ) := by
  classical
  obtain ⟨r, snf⟩ := N.smithNormalForm (Pi.basisFun ℤ (Fin m))
  rw [mem_submodule_iff_smithNormalFormCoordinates N r snf c] at hc
  have hfailure :
      (∃ i, i ∉ Set.range snf.f ∧ snf.bM.repr c i ≠ 0) ∨
        ∃ k, ¬snf.a k ∣ snf.bM.repr c (snf.f k) := by
    by_cases houtside : ∀ i, i ∉ Set.range snf.f → snf.bM.repr c i = 0
    · right
      have hnotdiv : ¬∀ k, snf.a k ∣ snf.bM.repr c (snf.f k) := by
        intro hdiv
        exact hc ⟨houtside, hdiv⟩
      simpa only [not_forall] using hnotdiv
    · left
      rw [not_forall] at houtside
      rcases houtside with ⟨i, hi⟩
      rw [Classical.not_imp] at hi
      exact ⟨i, hi.1, hi.2⟩
  -- A failed coordinate is either outside the Smith support or fails its divisibility test.
  rcases hfailure with ⟨i, hi, hci⟩ | ⟨k, hck⟩
  · let L : (Fin m → ℤ) →ₗ[ℤ] ℤ := snf.bM.coord i
    let d : ℤ := 2 * L c
    have hLc : L c ≠ 0 := hci
    have hd : d ≠ 0 := mul_ne_zero (by norm_num) hLc
    refine ⟨fun j ↦ (L (Pi.single j 1) : ℚ) / (d : ℚ), ?_, ?_⟩
    · intro y hy
      have hLy : L y = 0 := snf.repr_eq_zero_of_notMem_range ⟨y, hy⟩ hi
      rw [integerLinearMapRatio_dotProduct]
      refine ⟨0, ?_⟩
      simp [hLy]
    · rw [integerLinearMapRatio_dotProduct, ratQuotient_mem_intCastRange_iff _ _ hd]
      rintro ⟨q, hq⟩
      have heq : L c * 1 = L c * (2 * q) := by
        calc
          L c * 1 = L c := mul_one _
          _ = (2 * L c) * q := hq
          _ = L c * (2 * q) := by ring
      have hone : (1 : ℤ) = 2 * q := mul_left_cancel₀ hLc heq
      omega
  · let L : (Fin m → ℤ) →ₗ[ℤ] ℤ := snf.bM.coord (snf.f k)
    have hd : snf.a k ≠ 0 := by
      intro ha
      have hb : (snf.bN k : Fin m → ℤ) = 0 := by
        rw [snf.snf, ha, zero_smul]
      have hb' : snf.bN k = 0 := Subtype.ext hb
      exact snf.bN.ne_zero k hb'
    refine ⟨fun j ↦ (L (Pi.single j 1) : ℚ) / (snf.a k : ℚ), ?_, ?_⟩
    · intro y hy
      have hdiv :=
        (mem_submodule_iff_smithNormalFormCoordinates N r snf y).mp hy |>.2 k
      rw [integerLinearMapRatio_dotProduct]
      exact (ratQuotient_mem_intCastRange_iff _ _ hd).mpr hdiv
    · rw [integerLinearMapRatio_dotProduct, ratQuotient_mem_intCastRange_iff _ _ hd]
      exact hck

/-- The real dot product of
two integer vectors is the cast of an integer. -/
private lemma intCastDotProduct_mem_range
    {ι : Type*} [Fintype ι] (x z : ι → ℤ) :
    (fun i ↦ (x i : ℝ)) ⬝ᵥ (fun i ↦ (z i : ℝ)) ∈
      Set.range (Int.cast : ℤ → ℝ) := by
  -- The witness is the integer dot product before casting.
  refine ⟨x ⬝ᵥ z, ?_⟩
  simp [dotProduct]

/-- Casting a rational to
`ℝ` preserves and reflects whether it is an integer. -/
private lemma ratCast_mem_intCastRange_iff (q : ℚ) :
    (q : ℝ) ∈ Set.range (Int.cast : ℤ → ℝ) ↔
      q ∈ Set.range (Int.cast : ℤ → ℚ) := by
  -- Injectivity of the rational cast reflects the integer witness in either direction.
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    exact_mod_cast hz
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    exact_mod_cast hz

/-- Scaling one vector and
dividing the other by the same nonzero real leaves their dot product unchanged. -/
private lemma scale_dotProduct_div_cancel {ι : Type*} [Fintype ι]
    (d : ℝ) (hd : d ≠ 0) (v w : ι → ℝ) :
    (fun i ↦ d * v i) ⬝ᵥ (fun i ↦ w i / d) = v ⬝ᵥ w := by
  -- Cancel the common scale in each summand of the dot product.
  simp only [dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  calc
    d * v i * (w i / d) = (d * d⁻¹) * (v i * w i) := by ring
    _ = v i * w i := by rw [mul_inv_cancel₀ hd, one_mul]

/-- Integer Farkas lemma for rational linear systems. For
`A : Matrix (Fin m) (Fin n) ℚ` and `b : Fin m → ℚ`, the rational linear system
`A x = b` has no integer solution if and only if there exists a real row multiplier
`u` such that `u ᵥ* (A.map (Rat.castHom ℝ)) ∈ ℤ^n` and
`u ⬝ᵥ (fun i ↦ (b i : ℝ)) ∉ Set.range (Int.cast : ℤ → ℝ)`. -/
theorem integerFarkasLemma
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    ¬ hasIntegerSolution A b ↔
      ∃ u : Fin m → ℝ,
        u ᵥ* (A.map (Rat.castHom ℝ)) ∈ ℤ^n ∧
          u ⬝ᵥ (fun i ↦ (b i : ℝ)) ∉ Set.range (Int.cast : ℤ → ℝ) := by
  classical
  constructor
  · intro hNoSolution
    -- Clear the denominators of `A` and `b` simultaneously using one augmented matrix.
    let B : Matrix (Fin m) (Fin 1) ℚ := fun i _ ↦ b i
    let D : Matrix (Fin m) (Fin n ⊕ Fin 1) ℚ := Matrix.fromCols A B
    let C : Matrix (Fin m) (Fin n) ℤ := fun i j ↦ D.num i (Sum.inl j)
    let c : Fin m → ℤ := fun i ↦ D.num i (Sum.inr 0)
    let d : ℕ := D.den
    have hd : d ≠ 0 := D.den_ne_zero
    have hAcoeff (i : Fin m) (j : Fin n) :
        (C i j : ℚ) / (d : ℚ) = A i j := by
      exact Matrix.num_div_den D i (Sum.inl j)
    have hbcoeff (i : Fin m) : (c i : ℚ) / (d : ℚ) = b i := by
      exact Matrix.num_div_den D i (Sum.inr 0)
    have hcNotRange : c ∉ LinearMap.range C.mulVecLin := by
      intro hcRange
      rcases hcRange with ⟨x, hx⟩
      apply hNoSolution
      rw [hasIntegerSolution_iff]
      refine ⟨x, ?_⟩
      funext i
      have hxi := congrFun hx i
      simp only [Matrix.mulVecLin_apply] at hxi
      rw [← hbcoeff i, ← hxi]
      simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
      simp_rw [← hAcoeff i]
      simp only [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    obtain ⟨v, hvRange, hvc⟩ :=
      exists_rationalDotProduct_separator (LinearMap.range C.mulVecLin) c hcNotRange
    have hcolRange (j : Fin n) : (fun i ↦ C i j) ∈ LinearMap.range C.mulVecLin := by
      refine ⟨Pi.single j 1, ?_⟩
      change C *ᵥ Pi.single j 1 = fun i ↦ C i j
      ext i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hdr : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    have hAreal (i : Fin m) (j : Fin n) :
        (Rat.castHom ℝ) (A i j) = (C i j : ℝ) / (d : ℝ) := by
      have hcast := congrArg (Rat.castHom ℝ) (hAcoeff i j).symm
      simpa [Rat.cast_def, map_div₀, map_intCast, map_natCast] using hcast
    have hbreal (i : Fin m) : (b i : ℝ) = (c i : ℝ) / (d : ℝ) := by
      have hcast := congrArg (Rat.castHom ℝ) (hbcoeff i).symm
      simpa [Rat.cast_def, map_div₀, map_intCast, map_natCast] using hcast
    let u : Fin m → ℝ := fun i ↦ (d : ℝ) * (v i : ℝ)
    have hrow (j : Fin n) :
        (u ᵥ* A.map (Rat.castHom ℝ)) j =
          ((v ⬝ᵥ (fun i ↦ (C i j : ℚ)) : ℚ) : ℝ) := by
      have hv : (Rat.cast : ℚ → ℝ) ∘ v = (fun i ↦ (v i : ℝ)) := by
        funext i; simp [Function.comp_apply, Rat.cast_def]
      have hC : (Rat.cast : ℚ → ℝ) ∘ (fun i ↦ (C i j : ℚ)) = (fun i ↦ (C i j : ℝ)) := by
        funext i; simp [Function.comp_apply, Rat.cast_def]
      have hcastDot :
          ((v ⬝ᵥ (fun i ↦ (C i j : ℚ)) : ℚ) : ℝ) =
            (fun i ↦ (v i : ℝ)) ⬝ᵥ (fun i ↦ (C i j : ℝ)) := by
        simpa [hv, hC] using
          RingHom.map_dotProduct (Rat.castHom ℝ) v (fun i ↦ (C i j : ℚ))
      rw [hcastDot]
      simp only [Matrix.vecMul, Matrix.map_apply, u]
      simp_rw [hAreal]
      exact scale_dotProduct_div_cancel (d : ℝ) hdr
        (fun i ↦ (v i : ℝ)) (fun i ↦ (C i j : ℝ))
    have hright :
        u ⬝ᵥ (fun i ↦ (b i : ℝ)) =
          ((v ⬝ᵥ (fun i ↦ (c i : ℚ)) : ℚ) : ℝ) := by
      have hv : (Rat.cast : ℚ → ℝ) ∘ v = (fun i ↦ (v i : ℝ)) := by
        funext i; simp [Function.comp_apply, Rat.cast_def]
      have hc' : (Rat.cast : ℚ → ℝ) ∘ (fun i ↦ (c i : ℚ)) = (fun i ↦ (c i : ℝ)) := by
        funext i; simp [Function.comp_apply, Rat.cast_def]
      have hcastDot :
          ((v ⬝ᵥ (fun i ↦ (c i : ℚ)) : ℚ) : ℝ) =
            (fun i ↦ (v i : ℝ)) ⬝ᵥ (fun i ↦ (c i : ℝ)) := by
        simpa [hv, hc'] using
          RingHom.map_dotProduct (Rat.castHom ℝ) v (fun i ↦ (c i : ℚ))
      rw [hcastDot]
      simp only [u]
      simp_rw [hbreal]
      exact scale_dotProduct_div_cancel (d : ℝ) hdr
        (fun i ↦ (v i : ℝ)) (fun i ↦ (c i : ℝ))
    refine ⟨u, ?_, ?_⟩
    · rw [mem_integerVectors_iff_forall]
      intro j
      rw [hrow]
      exact ratCast_mem_intCastRange_iff _ |>.mpr (hvRange _ (hcolRange j))
    · rw [hright, ratCast_mem_intCastRange_iff]
      exact hvc
  · rintro ⟨u, huA, hub⟩ hSolution
    -- Any integer solution pairs with the integral row product to make `u ⬝ᵥ b` integral.
    rw [hasIntegerSolution_iff] at hSolution
    rcases hSolution with ⟨x, hx⟩
    rcases mem_integerVectors_iff.mp huA with ⟨z, hz⟩
    apply hub
    have hcastSolution :
        A.map (Rat.castHom ℝ) *ᵥ (fun j ↦ (x j : ℝ)) = fun i ↦ (b i : ℝ) := by
      funext i
      have hi := congrArg (Rat.castHom ℝ) (congrFun hx i)
      rw [RingHom.map_mulVec] at hi
      have hxcast : (Rat.cast : ℚ → ℝ) ∘ (fun j ↦ (x j : ℚ)) = (fun j ↦ (x j : ℝ)) := by
        funext j; simp [Function.comp_apply, Rat.cast_def]
      convert hi using 1 <;> simp [hxcast, Function.comp_apply, Rat.cast_def]
    rw [← hcastSolution, Matrix.dotProduct_mulVec, hz]
    exact intCastDotProduct_mem_range z x

end RationalLinearSystem

end

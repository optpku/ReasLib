module

public import ReasLib.Analysis.Convex.QuadraticConjugate

@[expose] public section

open Matrix

noncomputable section

variable {n : ℕ}

/- Proposition 4.13: the translated matrix range. -/
#check (quadratic_affine_range : Matrix (Fin n) (Fin n) ℝ →
    EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)))

/- Proposition 4.13: membership in the translated range. -/
#check (mem_quadratic_affine_range_iff : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (b y : (EuclideanSpace ℝ (Fin n))),
    y ∈ quadratic_affine_range A b ↔ y - b ∈ LinearMap.range A.toEuclideanLin)

/- Proposition 4.13: the Euclidean inner product is the coordinate dot product,
with real conjugation and symmetry giving the original argument order. -/
#check (EuclideanSpace.inner_eq_star_dotProduct :
    ∀ (y x : EuclideanSpace ℝ (Fin n)),
      inner ℝ y x = dotProduct x.ofLp (star y.ofLp))

/- Proposition 4.13: the supremum and global maximizer characterization. -/
#check (erealSsupCoeRangeEq_iff_isMaxOn : ∀ (φ : (EuclideanSpace ℝ (Fin n)) → ℝ) (x : (EuclideanSpace ℝ (Fin n))),
    sSup (Set.range fun z : (EuclideanSpace ℝ (Fin n)) ↦ ((φ z : ℝ) : EReal)) = (φ x : EReal) ↔
      IsMaxOn φ Set.univ x)

/- Proposition 4.13: the objective along a kernel ray. -/
#check (quadraticAffineObjective_on_kernel_ray : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (b y v : (EuclideanSpace ℝ (Fin n))) (c α : ℝ) (hv : A *ᵥ v = 0),
    dotProduct y (α • v) - quadratic_affine_function A b c (α • v) =
      α * dotProduct (y - b) v - c)

/- Proposition 4.13: unique solvability within the range. -/
#check (quadratic_positive_semidefinite_range_preimage_existsUnique : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef) (y : (EuclideanSpace ℝ (Fin n)))
    (hy : y ∈ LinearMap.range A.toEuclideanLin),
    ∃! x : (EuclideanSpace ℝ (Fin n)), x ∈ LinearMap.range A.toEuclideanLin ∧ A *ᵥ x = y)

/- Proposition 4.13: the finite conjugate branch. -/
#check (convex_quadratic_function_conjugate_eq_of_mem_quadratic_affine_range : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef) (b y x : (EuclideanSpace ℝ (Fin n))) (c : ℝ)
    (hx : x ∈ LinearMap.range A.toEuclideanLin) (hAx : A *ᵥ x = y - b),
    conjugate_function_primal (fun z : (EuclideanSpace ℝ (Fin n)) ↦ (quadratic_affine_function A b c z : EReal)) y =
      (((1 / 2 : ℝ) * dotProduct (y - b) x - c : ℝ) : EReal))

/- Proposition 4.13: the infinite conjugate branch. -/
#check (QuadraticConjugate.eq_top_of_not_mem_range : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef) (b y : (EuclideanSpace ℝ (Fin n))) (c : ℝ)
    (hy : y ∉ quadratic_affine_range A b),
    conjugate_function_primal (fun z : (EuclideanSpace ℝ (Fin n)) ↦ (quadratic_affine_function A b c z : EReal)) y = ⊤)

/- Proposition 4.13: the conjugate of a positive-semidefinite quadratic-affine function. -/
#check (convex_quadratic_function_conjugate_eq : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef)
    (b y : (EuclideanSpace ℝ (Fin n))) (c : ℝ),
    (y ∈ quadratic_affine_range A b →
      ∃ x : (EuclideanSpace ℝ (Fin n)),
        x ∈ LinearMap.range A.toEuclideanLin ∧
          A *ᵥ x = y - b ∧
          conjugate_function_primal (fun z : (EuclideanSpace ℝ (Fin n)) ↦ (quadratic_affine_function A b c z : EReal)) y =
            (((1 / 2 : ℝ) * dotProduct (y - b) x - c : ℝ) : EReal)) ∧
      (y ∉ quadratic_affine_range A b →
        conjugate_function_primal (fun z : (EuclideanSpace ℝ (Fin n)) ↦ (quadratic_affine_function A b c z : EReal)) y = ⊤))

end

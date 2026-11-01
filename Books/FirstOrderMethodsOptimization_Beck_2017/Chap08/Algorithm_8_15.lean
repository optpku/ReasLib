module

public import ReasLib.Optimization.Algorithms.Feasibility.DualProjectedSubgradientLP

open Matrix

#check (DualProjectedSubgradientLP.scoreVector :
    ∀ {m n : ℕ},
      Matrix (Fin m) (Fin n) ℝ →
      (Fin n → ℝ) →
      (Fin m → NNReal) →
      Fin n → ℝ)

/- Algorithm 8.15: the score is `c + Aᵀ λ`; the supplied index rule selects a simplex
vertex, whose Euclidean residual determines the normalized nonnegative multiplier update.
The checks below retain all named stages, recursion laws, and the admissibility condition. -/
#check (DualProjectedSubgradientLP.scoreVector_apply :
    ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ) (lam : Fin m → NNReal) (i : Fin n),
    DualProjectedSubgradientLP.scoreVector A c lam i =
      c i + (Aᵀ *ᵥ fun j ↦ (lam j : ℝ)) i)

#check (DualProjectedSubgradientLP.selectedIndex :
    ∀ {m n : ℕ},
      ((Fin m → NNReal) → Fin n) →
      (Fin m → NNReal) →
      Fin n)

#check (DualProjectedSubgradientLP.primalVertex :
    ∀ {m n : ℕ},
      ((Fin m → NNReal) → Fin n) →
      (Fin m → NNReal) →
      Fin n → ℝ)

#check (DualProjectedSubgradientLP.primalVertex_eq :
    ∀ {m n : ℕ} (iSel : (Fin m → NNReal) → Fin n) (lam : Fin m → NNReal),
    DualProjectedSubgradientLP.primalVertex iSel lam =
      Pi.single (DualProjectedSubgradientLP.selectedIndex iSel lam) 1)

#check (DualProjectedSubgradientLP.residualVector :
    ∀ {m n : ℕ},
      Matrix (Fin m) (Fin n) ℝ →
      (Fin m → ℝ) →
      (Fin n → ℝ) →
      EuclideanSpace ℝ (Fin m))

#check (DualProjectedSubgradientLP.residualVector_apply :
    ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) (i : Fin m),
    DualProjectedSubgradientLP.residualVector A b x i = (A *ᵥ x) i - b i)

#check (DualProjectedSubgradientLP.multiplierUpdate :
    ∀ {m n : ℕ},
      Matrix (Fin m) (Fin n) ℝ →
      (Fin m → ℝ) →
      ((Fin m → NNReal) → Fin n) →
      ℕ →
      (Fin m → NNReal) →
      Fin m → NNReal)

#check (DualProjectedSubgradientLP.iterate :
    ∀ {m n : ℕ},
      Matrix (Fin m) (Fin n) ℝ →
      (Fin m → ℝ) →
      ((Fin m → NNReal) → Fin n) →
      (Fin m → NNReal) →
      ℕ → Fin m → NNReal)

#check (DualProjectedSubgradientLP.selectedIndexIterate :
    ∀ {m n : ℕ},
      Matrix (Fin m) (Fin n) ℝ →
      (Fin m → ℝ) →
      ((Fin m → NNReal) → Fin n) →
      (Fin m → NNReal) →
      ℕ →
      Fin n)

#check (DualProjectedSubgradientLP.primalIterate :
    ∀ {m n : ℕ},
      Matrix (Fin m) (Fin n) ℝ →
      (Fin m → ℝ) →
      ((Fin m → NNReal) → Fin n) →
      (Fin m → NNReal) →
      ℕ →
      Fin n → ℝ)

#check (DualProjectedSubgradientLP.IsAdmissible :
    ∀ {m n : ℕ},
      Matrix (Fin m) (Fin n) ℝ →
      (Fin n → ℝ) →
      ((Fin m → NNReal) → Fin n) →
      Prop)

#check (DualProjectedSubgradientLP.iterate_zero :
    ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (iSel : (Fin m → NNReal) → Fin n) (lam0 : Fin m → NNReal),
    DualProjectedSubgradientLP.iterate A b iSel lam0 0 = lam0)

#check (DualProjectedSubgradientLP.selectedIndexIterate_eq :
    ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (iSel : (Fin m → NNReal) → Fin n) (lam0 : Fin m → NNReal) (k : ℕ),
    DualProjectedSubgradientLP.selectedIndexIterate A b iSel lam0 k =
      DualProjectedSubgradientLP.selectedIndex iSel
        (DualProjectedSubgradientLP.iterate A b iSel lam0 k))

#check (DualProjectedSubgradientLP.primalIterate_eq :
    ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (iSel : (Fin m → NNReal) → Fin n) (lam0 : Fin m → NNReal) (k : ℕ),
    DualProjectedSubgradientLP.primalIterate A b iSel lam0 k =
      DualProjectedSubgradientLP.primalVertex iSel
        (DualProjectedSubgradientLP.iterate A b iSel lam0 k))

#check (DualProjectedSubgradientLP.iterate_succ :
    ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (iSel : (Fin m → NNReal) → Fin n) (lam0 : Fin m → NNReal) (k : ℕ),
    DualProjectedSubgradientLP.iterate A b iSel lam0 (k + 1) =
      DualProjectedSubgradientLP.multiplierUpdate A b iSel k (DualProjectedSubgradientLP.iterate A b iSel lam0 k))

#check (DualProjectedSubgradientLP.selectedIndexIterate_minimizes :
    ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (iSel : (Fin m → NNReal) → Fin n) (lam0 : Fin m → NNReal)
    (c : Fin n → ℝ) (_ : DualProjectedSubgradientLP.IsAdmissible A c iSel) (k : ℕ)
    (j : Fin n),
    DualProjectedSubgradientLP.scoreVector A c
        (DualProjectedSubgradientLP.iterate A b iSel lam0 k)
        (DualProjectedSubgradientLP.selectedIndexIterate A b iSel lam0 k) ≤
      DualProjectedSubgradientLP.scoreVector A c (DualProjectedSubgradientLP.iterate A b iSel lam0 k) j)

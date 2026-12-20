/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.HeatSemigroup.Power
public import ReasLib.Topology.Algebra.InfiniteSum.Multiplicity

/-!
# Traces of positive spectral multipliers

The trace is stated as a sum of diagonal coefficients in any Hilbert
basis. Positivity permits changing the order of summation in Parseval's
identity. A summable list of eigenvalues gives absolute convergence
without a separability hypothesis or a fixed enumeration.
-/

public section
noncomputable section

open scoped InnerProductSpace

namespace HilbertBasis

variable {ι κ X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (b : HilbertBasis ι ℝ X) (d : HilbertBasis κ ℝ X)

/-- Sum the diagonal of a nonnegative summable real spectral multiplier
in an arbitrary orthonormal basis. -/
theorem hasSum_diagonal_of_repr {m : ι → ℝ} {t : ℝ} {T : X →L[ℝ] X}
    (hT : ∀ x i, b.repr (T x) i = m i * b.repr x i)
    (hpos : ∀ i, 0 ≤ m i) (hs : HasSum m t) :
    HasSum (fun j ↦ ⟪d j, T (d j)⟫_ℝ) t := by
  let f := fun (p : ι × κ) ↦ m p.1 * ⟪b p.1, d p.2⟫_ℝ ^ 2
  have hi (i : ι) : HasSum (fun j ↦ f (i,j)) (m i) := by
    simpa only [f, real_inner_comm (b i), b.orthonormal.norm_eq_one i, one_pow, mul_one] using
      (d.hasSum_inner_sq (b i)).mul_left (m i)
  have hj (j : κ) : HasSum (fun i ↦ f (i,j)) ⟪d j, T (d j)⟫_ℝ := by
    refine (b.hasSum_inner_mul_inner (d j) (T (d j))).congr_fun fun i ↦ ?_
    rw [← b.repr_apply_apply, hT, b.repr_apply_apply]
    simp only [f, real_inner_comm (d j)]
    ring
  have hf : Summable f := by
    refine (summable_prod_of_nonneg (f := f)
      (fun p ↦ mul_nonneg (hpos _) (sq_nonneg _))).mpr ⟨fun i ↦ (hi i).summable, ?_⟩
    simpa only [(hi _).tsum_eq] using hs.summable
  have ht := (hf.hasSum.prod_fiberwise hi).unique hs
  rw [← ht]
  exact ((Equiv.prodComm κ ι).hasSum_iff.mpr hf.hasSum).prod_fiberwise hj

/-- One summable inverse moment controls the heat traces of every order
at positive times. -/
theorem summable_heatPower_of_div {lam m : ι → ℝ} (hlam : ∀ i, 0 < lam i)
    (hm : ∀ i, 0 ≤ m i) (hs : Summable fun i ↦ m i / lam i)
    (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable fun i ↦ m i * (lam i ^ k * Real.exp (-lam i * t)) := by
  refine Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (hm i) (mul_nonneg (pow_nonneg (hlam i).le _) (Real.exp_pos _).le))
    (fun i ↦ ?_) (hs.mul_right (heatPowerBound (k + 1) t))
  have h := (le_abs_self _).trans (norm_heatPowerCoeff_le (k + 1) ht (hlam i).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (div_nonneg (hm i) (hlam i).le))
  rw [pow_succ', mul_assoc (lam i), ← mul_assoc (m i / lam i), div_mul_cancel₀ _ (hlam i).ne']

/-- Sum a diagonal with a finite multiplicity at each spectral value. -/
theorem hasSum_diagonal_of_multiplicity {m : ι → ℕ} {a : ι → ℝ}
    (e : HilbertBasis (Σ i, Fin (m i)) ℝ X) {T : X →L[ℝ] X} {Z : ℝ}
    (hT : ∀ x i, e.repr (T x) i = a i.1 * e.repr x i)
    (ha : ∀ i, 0 ≤ a i) (hs : HasSum (fun i ↦ (m i : ℝ) * a i) Z) :
    HasSum (fun j ↦ ⟪d j, T (d j)⟫_ℝ) Z := by
  apply e.hasSum_diagonal_of_repr d hT (fun i ↦ ha i.1)
  exact (Real.hasSum_sigma_fin_iff ha).mpr hs

/-- The trace of the heat semigroup can be evaluated in any basis. -/
theorem hasSum_diagonal_heatSemigroup {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {t Z : ℝ} (ht : 0 ≤ t) (hs : HasSum (fun i ↦ Real.exp (-lam i * t)) Z) :
    HasSum (fun j ↦ ⟪d j, b.heatSemigroup hlam t (d j)⟫_ℝ) Z :=
  b.hasSum_diagonal_of_repr d (b.heatSemigroup_repr_apply hlam ht)
    (fun _ ↦ (Real.exp_pos _).le) hs

end HilbertBasis

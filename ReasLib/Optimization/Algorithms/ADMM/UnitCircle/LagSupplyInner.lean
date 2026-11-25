module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LagSupplyPairing
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.DiscountedLagSupply
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LagOperator

public section

open scoped BigOperators ComplexConjugate
open ADMM.ConvergenceProof (coordinateSquare)

namespace ADMM.UnitCircle.Supply

/-- For discounted square-summable point and normal sequences, the scalar
lag total embedded in ℂ is the inner product of the normal coordinate with the
weighted backward and forward lag differences of the point coordinate. -/
theorem weighted_lagTerm_inner {m ℓ : ℕ} (c : LagWeights ℓ) (b : Fin 2)
    (α : ℝ) (x g : ℕ → Fin m → ℝ)
    (hx : Summable (fun k ↦ timeWeight α k * coordinateSquare (x k)))
    (hg : Summable (fun k ↦ timeWeight α k * coordinateSquare (g k)))
    (a : Fin m) (i : Fin ℓ) :
    ((∑' k, timeWeight α k * lagCoordinateSupply x g
      (c.backward b i) (c.forward b i) a (i.val + 1) k : ℝ) : ℂ) =
      inner ℂ (complexLp α g hg a) (Fourier.lagTerm c α b i (complexLp α x hx a)) := by
  rw [weighted_lagCoordinate_pairing α x g hx hg]
  simp only [Fourier.lagTerm, Fourier.backwardDifference, Fourier.forwardDifference,
    inner_add_right, inner_sub_right, inner_smul_right]
  rw [← Fourier.delay_inner_swap ((i.val + 1 : ℕ) : ℤ)]
  simp only [lp.inner_eq_tsum, RCLike.inner_apply', complexLp_apply, Fourier.delay_apply,
    timeWeight, Complex.ofReal_pow]

/-- For discounted square-summable point and normal sequences, the real
supply total for a single lag, embedded in ℂ, equals the sum of the lag-term
inner products over the physical coordinates. -/
theorem weighted_lagSupply_inner {m ℓ : ℕ} (c : LagWeights ℓ) (b : Fin 2)
    (α : ℝ) (x g : ℕ → Fin m → ℝ)
    (hx : Summable (fun k ↦ timeWeight α k * coordinateSquare (x k)))
    (hg : Summable (fun k ↦ timeWeight α k * coordinateSquare (g k))) (i : Fin ℓ) :
    ((∑' k, timeWeight α k * lagSupply x g
      (c.backward b i) (c.forward b i) (i.val + 1) k : ℝ) : ℂ) =
      ∑ a : Fin m, inner ℂ (complexLp α g hg a)
        (Fourier.lagTerm c α b i (complexLp α x hx a)) := by
  rw [weighted_lagSupply_eq_coordinate_totals α x g hx hg, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact weighted_lagTerm_inner c b α x g hx hg a i

/-- For discounted square-summable point and normal sequences, the real
convex block supply total, embedded in ℂ, equals the sum of the coordinate
inner products of the normal with the bilateral Fourier lag operator on the point. -/
theorem weighted_blockSupply_inner {m ℓ : ℕ} (c : LagWeights ℓ) (b : Fin 2)
    (α : ℝ) (x g : ℕ → Fin m → ℝ)
    (hx : Summable (fun k ↦ timeWeight α k * coordinateSquare (x k)))
    (hg : Summable (fun k ↦ timeWeight α k * coordinateSquare (g k))) :
    ((∑' k, timeWeight α k * blockSupply c b x g k : ℝ) : ℂ) =
      ∑ a : Fin m, inner ℂ (complexLp α g hg a)
        (Fourier.lagOperator c α b (complexLp α x hx a)) := by
  rw [weighted_blockSupply_eq_totals c b α x g hx hg]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum]
  rw [weighted_origin_dot_pairing α x g hx hg]
  simp only [weighted_lagSupply_inner c b α x g hx hg]
  simp only [Fourier.lagOperator, inner_add_right, inner_smul_right, inner_sum,
    Finset.sum_add_distrib, Finset.mul_sum, lp.inner_eq_tsum, RCLike.inner_apply',
    complexLp_apply]
  rw [Finset.sum_comm]

end ADMM.UnitCircle.Supply

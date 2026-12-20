/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.NumberTheory.LSeries.ZetaZeroHeights
public import ReasLib.Analysis.InnerProductSpace.HeatSemigroup.Trace

/-!
# Heat flow on the multiset of zero heights

The spectral model records each nontrivial zero with its own order as
multiplicity. Its eigenvalues are the squared imaginary parts, even
without assuming the Riemann hypothesis. The inverse moment controls
every heat moment and the trace in any Hilbert basis.
-/

@[expose] public section
noncomputable section

open scoped lp InnerProductSpace

namespace riemannZeta

/-- Counting measure on the divisor of ξ, with multiplicity. -/
abbrev ZeroCopy := Σ ρ : NontrivialZero, Fin (order ρ).toNat

abbrev ZeroSpace := ℓ²(ZeroCopy, ℝ)

/-- The spectral basis indexed by copies of nontrivial zeros. -/
def zeroBasis : HilbertBasis ZeroCopy ℝ ZeroSpace :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)

def zeroEigenvalue (i : ZeroCopy) : ℝ := (i.1 : ℂ).im ^ 2

theorem zeroEigenvalue_nonneg (i : ZeroCopy) : 0 ≤ zeroEigenvalue i :=
  i.1.sq_im_pos.le

/-- The heat semigroup determined by the ordinates of the zeros. -/
def zeroHeatSemigroup (t : ℝ) : ZeroSpace →L[ℝ] ZeroSpace :=
  zeroBasis.heatSemigroup zeroEigenvalue_nonneg t

/-- Heat moments with the exact multiplicities of the zeros. -/
def zeroHeatMoment (k : ℕ) (t : ℝ) : ℝ :=
  ∑' ρ : NontrivialZero, (order ρ : ℝ) *
    (((ρ : ℂ).im ^ 2) ^ k * Real.exp (-(ρ : ℂ).im ^ 2 * t))

/-- The zeroth heat moment. -/
def zeroHeatTrace (t : ℝ) : ℝ := zeroHeatMoment 0 t

variable {t : ℝ}

theorem hasSum_zeroHeatMoment (k : ℕ) (ht : 0 < t) :
    HasSum (fun ρ : NontrivialZero ↦ (order ρ : ℝ) *
      (((ρ : ℂ).im ^ 2) ^ k * Real.exp (-(ρ : ℂ).im ^ 2 * t))) (zeroHeatMoment k t) :=
  (HilbertBasis.summable_heatPower_of_div NontrivialZero.sq_im_pos
    (fun ρ ↦ zero_le_one.trans ρ.one_le_order) summable_order_div_sq_im k ht).hasSum

theorem hasSum_zeroHeatTrace (ht : 0 < t) :
    HasSum (fun ρ : NontrivialZero ↦ (order ρ : ℝ) * Real.exp (-(ρ : ℂ).im ^ 2 * t))
      (zeroHeatTrace t) := by
  simpa only [pow_zero, one_mul, zeroHeatTrace] using hasSum_zeroHeatMoment 0 ht

variable {κ : Type*} (d : HilbertBasis κ ℝ ZeroSpace)

theorem hasSum_diagonal_zeroHeatPower (k : ℕ) (ht : 0 < t) :
    HasSum (fun i ↦ ⟪d i, zeroBasis.heatPower zeroEigenvalue_nonneg k t (d i)⟫_ℝ)
      (zeroHeatMoment k t) := by
  refine d.hasSum_diagonal_of_multiplicity zeroBasis (m := fun ρ : NontrivialZero ↦ (order ρ).toNat)
    (a := fun ρ : NontrivialZero ↦ ((ρ : ℂ).im ^ 2) ^ k * Real.exp (-(ρ : ℂ).im ^ 2 * t))
    (zeroBasis.heatPower_repr_apply zeroEigenvalue_nonneg k ht) (fun _ ↦ by positivity) ?_
  refine (hasSum_zeroHeatMoment k ht).congr_fun fun ρ ↦ ?_
  have hn : 0 ≤ order ρ := le_trans zero_le_one (one_le_order_of_zero ρ.zero)
  rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hn]

/-- Changing the basis leaves the heat trace unchanged. -/
theorem hasSum_diagonal_zeroHeatSemigroup (ht : 0 < t) :
    HasSum (fun i ↦ ⟪d i, zeroHeatSemigroup t (d i)⟫_ℝ) (zeroHeatTrace t) := by
  simpa only [HilbertBasis.heatPower_zero, zeroHeatTrace, zeroHeatSemigroup] using
    hasSum_diagonal_zeroHeatPower d 0 ht

end riemannZeta

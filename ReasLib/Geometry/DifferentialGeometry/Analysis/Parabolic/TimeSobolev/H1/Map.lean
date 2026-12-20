/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Basic
import ReasLib.MeasureTheory.Function.LpSpace.Transport

/-!
# Maps on time Sobolev spaces

Applying a bounded linear map to the values of an H¹ curve acts on its initial
value and its L² derivative separately. It commutes with both evaluation on the
closed interval and passage to L².
-/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev.timeH1

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {T : ℝ}

/-- Zero initial value and prescribed L² derivative. -/
def ofDeriv : timeL2 X T →ₗᵢ[ℝ] timeH1 X T where
  toFun := mk 0
  map_add' u v := ext (by simp) rfl
  map_smul' c u := ext (by simp) rfl
  norm_map' := norm_mk_zero_left

private theorem norm_mk_map_le (L : X →L[ℝ] Y) (u : timeH1 X T) :
    ‖mk (L u.initial) (L.compLpL 2 (timeMeasure T) u.deriv)‖ ≤ ‖L‖ * ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sq_eq, initial_mk, deriv_mk, mul_pow, norm_sq_eq, mul_add, ← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) _)
    (pow_le_pow_left₀ (norm_nonneg _) (L.norm_compLp_le _) _)

def map (L : X →L[ℝ] Y) : timeH1 X T →L[ℝ] timeH1 Y T :=
  LinearMap.mkContinuous
    { toFun := fun u => mk (L u.initial) (L.compLpL 2 (timeMeasure T) u.deriv)
      map_add' := fun u v => by
        apply ext <;> simp only [initial_mk, initial_add, deriv_mk, deriv_add, map_add]
      map_smul' := fun c u => by
        apply ext <;> simp only [initial_mk, initial_smul, deriv_mk, deriv_smul,
          map_smul, RingHom.id_apply] }
    ‖L‖ (norm_mk_map_le L)

@[simp] theorem initial_map (L : X →L[ℝ] Y) (u : timeH1 X T) :
    (map L u).initial = L u.initial := rfl

@[simp] theorem deriv_map (L : X →L[ℝ] Y) (u : timeH1 X T) :
    (map L u).deriv = L.compLpL 2 (timeMeasure T) u.deriv := rfl

theorem norm_map_le (L : X →L[ℝ] Y) (u : timeH1 X T) :
    ‖map L u‖ ≤ ‖L‖ * ‖u‖ :=
  norm_mk_map_le L u

theorem map_comp (A : Y →L[ℝ] Z) (B : X →L[ℝ] Y) :
    map (T := T) (A.comp B) = (map A).comp (map B) := by
  apply ContinuousLinearMap.ext
  intro u
  exact ext rfl (A.compLpL_comp_apply B u.deriv)

theorem norm_map_isometry (A : X →ₗᵢ[ℝ] Y) (u : timeH1 X T) :
    ‖map A.toContinuousLinearMap u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq, initial_map, deriv_map, norm_sq_eq]
  exact congrArg₂ (· + ·) (congrArg (· ^ 2) (A.norm_map _))
    (congrArg (· ^ 2) ((A.compLp 2 (timeMeasure T)).norm_map _))

variable [CompleteSpace X] [CompleteSpace Y]

theorem toFun_map (L : X →L[ℝ] Y) (u : timeH1 X T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (map L u).toFun t = L (u.toFun t) := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have h : (map L u).deriv =ᵐ[timeMeasure T] fun s => L (u.deriv s) :=
    L.coeFn_compLpL u.deriv
  rw [toFun_apply, initial_map, h.intervalIntegral_eq_of_mem_Icc h0 ht,
    L.intervalIntegral_comp_comm (u.intervalIntegrable_deriv h0 ht), toFun_apply, map_add]

theorem toFunL2_map (L : X →L[ℝ] Y) (u : timeH1 X T) :
    (map L u).toFunL2 = L.compLpL 2 (timeMeasure T) u.toFunL2 := by
  apply Lp.ext
  have hmem : ∀ᵐ t ∂timeMeasure T, t ∈ Icc 0 T := ae_restrict_mem measurableSet_Icc
  filter_upwards [coeFn_ofContinuousOn (map L u).continuousOn_toFun, L.coeFn_compLpL u.toFunL2,
    coeFn_ofContinuousOn u.continuousOn_toFun, hmem] with t hv hL hu ht
  change (map L u).toFunL2 t = _ at hv
  change u.toFunL2 t = _ at hu
  rw [hv, hL, hu, toFun_map L u ht]

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev.timeH1

/-
Copyright (c) 2024 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
-/
import ReasLib.Analysis.Convex.SignedCombination
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Basic
noncomputable section
open Set BigOperators
open scoped Pointwise
namespace OptlibRecovery.L1
def l₁ (n : ℕ) := PiLp 1 (fun _ : Fin n => ℝ)
variable {α : Type*} [NormedAddCommGroup α] [InnerProductSpace ℝ α] [FiniteDimensional ℝ α]
local notation "b" => Module.finBasis ℝ α
-- WithLp wrapping is the version representation bridge; the original coordinates are unchanged.
noncomputable def f : Fin (Module.finrank ℝ α) → PiLp 1 (fun _ : Fin (Module.finrank ℝ α) => ℝ) :=
  fun i => WithLp.toLp 1 (fun j => if i = j then ‖b i‖ else 0)
noncomputable def σ := (b).constrL f
lemma f_apply (i j : Fin (Module.finrank ℝ α)) : (f (α := α) i) j = if i = j then ‖b i‖ else 0 := rfl
lemma f_eq_single (i : Fin (Module.finrank ℝ α)) : f i = PiLp.single 1 i ‖b i‖ := by
  ext j
  simp only [f_apply,PiLp.single_apply,eq_comm]
theorem continuous_map_sigma : Continuous (σ (α := α)) := ContinuousLinearMap.continuous _
theorem sigma_orthogonal_same_index {i j : Fin (Module.finrank ℝ α)} (h : i = j) :
    (σ (b i)) j = ‖b i‖ := by simp [σ,f_apply,h]
theorem sigma_orthogonal_diff_index {i j : Fin (Module.finrank ℝ α)} (h : i ≠ j) :
    (σ (b i)) j = 0 := by simp [σ,f_apply,h]
-- The original PiLp-valued lambda is represented by the canonical toLp constructor.
theorem sigma_apply_basis (i : Fin (Module.finrank ℝ α)) :
    σ (b i) = WithLp.toLp 1 (fun j => if i = j then ‖b i‖ else 0) :=
  (b).constrL_basis f i
theorem sigma_norm_apply : ∀ x, ∀ j, ∑ i, ((b).repr x i) • (σ (b i)) j =
    ((b).repr x j)*‖b j‖ := by
  intro x j
  simpa only [σ,Module.Basis.constrL_basis,f_apply,smul_eq_mul,mul_ite,mul_zero] using
    Fintype.sum_ite_eq' j (fun i => ((b).repr x i)*‖b i‖)
theorem sigma_decompose_apply : ∀ x, ∀ j, (σ x) j = ∑ i, ((b).repr x i) • (σ (b i)) j := by
  intro x j
  simp only [σ,Module.Basis.constrL_basis]
  rw [Module.Basis.constrL_apply]
  simp only [Module.Basis.equivFun_apply,WithLp.ofLp_sum,Finset.sum_apply,WithLp.ofLp_smul,Pi.smul_apply]
lemma sigma_coordinate (x : α) (j : Fin (Module.finrank ℝ α)) :
    (σ x) j = ((b).repr x j)*‖b j‖ := by
  rw [sigma_decompose_apply,sigma_norm_apply]
theorem l1_norm_eq : ∀ x, ‖σ x‖ = ∑ i, ‖(b).repr x i‖*‖b i‖ := by
  intro x
  rw [PiLp.norm_eq_of_L1]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [sigma_coordinate,norm_mul,norm_norm]
theorem l1Ball_sub_convexHull {x : α} {r : ℝ} (hr : r > 0) (hn : Module.finrank ℝ α ≠ 0) :
    σ.toFun ⁻¹' Metric.ball (σ.toFun x) r ⊆
      convexHull ℝ (({x} : Set α)+((⋃ i, {(r/‖b i‖) • b i}) ∪ (⋃ i, {-(r/‖b i‖) • b i}))) := by
  intro y hy
  letI : NeZero (Module.finrank ℝ α) := ⟨hn⟩
  let a := fun i => ((b).repr (y-x) i)*‖b i‖/r
  let v := fun i => (r/‖b i‖) • b i
  have hnorm : ‖σ (y-x)‖ < r := by
    change ‖σ y-σ x‖ < r at hy
    rw [←map_sub] at hy
    exact hy
  have hweights : ∑ i, |a i| ≤ 1 := by
    have heq : ∑ i, |a i| = ‖σ (y-x)‖/r := by
      rw [l1_norm_eq]
      simp only [a,abs_div,abs_mul,abs_of_pos hr,abs_norm,Real.norm_eq_abs,Finset.sum_div]
    rw [heq]
    exact (div_le_one hr).mpr hnorm.le
  have heq : (∑ i, a i • v i) = y-x := by
    calc
      _ = ∑ i, ((b).repr (y-x) i) • b i := by
        apply Finset.sum_congr rfl
        intro i hi
        dsimp only [a,v]
        rw [smul_smul]
        congr 1
        field_simp [norm_ne_zero_iff.mpr ((b).ne_zero i),hr.ne']
      _ = y-x := (b).sum_repr _
  have hm := sum_mem_convexHull_range_union_neg_of_sum_abs_le_one a v hweights
  rw [heq] at hm
  have hsubset : range v ∪ -range v ⊆
      ((⋃ i, {(r/‖b i‖) • b i}) ∪ (⋃ i, {-(r/‖b i‖) • b i})) := by
    rintro z (⟨i,rfl⟩ | hz)
    · exact Or.inl (mem_iUnion.mpr ⟨i,rfl⟩)
    · obtain ⟨i,hi⟩ := (show -z ∈ range v from hz)
      have heq : z = -v i := by
        simpa only [neg_neg] using (congrArg Neg.neg hi).symm
      exact Or.inr (mem_iUnion.mpr ⟨i,by simpa only [v,neg_smul] using heq⟩)
  have hm' := (convexHull_mono hsubset) hm
  rw [convexHull_add]
  have hz := Set.add_mem_add (subset_convexHull ℝ _ (by simp : x ∈ ({x} : Set α))) hm'
  convert hz using 1 <;> abel
theorem sigma_is_injective : Function.Injective (σ (α := α)) := by
  have hf : (f (α := α)) = fun i => PiLp.single 1 i ‖b i‖ := funext f_eq_single
  have hli : LinearIndependent ℝ (f (α := α)) := by
    rw [hf]
    exact PiLp.linearIndependent_single_of_ne_zero (p := 1) (𝕜 := ℝ) (M := ℝ)
      (fun i => norm_ne_zero_iff.mpr ((b).ne_zero i))
  exact (b).injective_constr_of_linearIndependent hli
end OptlibRecovery.L1

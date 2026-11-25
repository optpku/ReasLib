module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

public section

/-- If two real linear functionals `L` and `M` have the same kernel and `L w = 1`, then
`M` is `L` scaled by `M w`. -/
lemma LinearMap.eq_smul_of_ker_eq_of_apply_eq_one
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L M : E →ₗ[ℝ] ℝ} {w : E}
    (hker : LinearMap.ker L = LinearMap.ker M)
    (hw : L w = 1) :
    M = (M w) • L := by
  ext x
  let x₀ : E := x - (L x) • w
  have hx₀_mem_L : x₀ ∈ LinearMap.ker L := by
    refine LinearMap.mem_ker.2 ?_
    dsimp [x₀]
    rw [LinearMap.map_sub, LinearMap.map_smul, hw]
    ring
  have hx₀_mem_M : x₀ ∈ LinearMap.ker M := by
    rw [← hker]
    exact hx₀_mem_L
  have hx_split : x = x₀ + (L x) • w := by
    dsimp [x₀]
    abel
  have hx₀_eval_M : M x₀ = 0 := LinearMap.mem_ker.mp hx₀_mem_M
  calc
    M x = M (x₀ + (L x) • w) := by simpa using congrArg M hx_split
    _ = M x₀ + M ((L x) • w) := by rw [LinearMap.map_add]
    _ = 0 + (L x) * M w := by simp [hx₀_eval_M]
    _ = ((M w) • L) x := by simp [smul_eq_mul, mul_comm]

/-- If `w ∈ D` and `L w = 1`, the kernel cut `D ⊓ LinearMap.ker L` has codimension
one in `D`. -/
theorem submodule_finrank_inf_ker_add_one_of_eval_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (D : Submodule ℝ E) (L : E →ₗ[ℝ] ℝ) {w : E}
    (hwD : w ∈ D) (hw : L w = 1) :
    Module.finrank ℝ ↥(D ⊓ LinearMap.ker L) + 1 = Module.finrank ℝ ↥D := by
  have hne : L.domRestrict D ≠ 0 := by
    -- Evaluating the restricted map on the chosen witness prevents it from vanishing.
    intro hzero
    have hvalue := congrArg (fun f : D →ₗ[ℝ] ℝ ↦ f ⟨w, hwD⟩) hzero
    simp [LinearMap.domRestrict_apply, hw] at hvalue
  have hdim :
      Module.finrank ℝ ↥(LinearMap.ker (L.domRestrict D)) + 1 =
        Module.finrank ℝ ↥D := by
    simpa using Module.Dual.finrank_ker_add_one_of_ne_zero (f := L.domRestrict D) hne
  have hmap :
      (LinearMap.ker (L.domRestrict D)).map D.subtype = D ⊓ LinearMap.ker L := by
    rw [LinearMap.ker_domRestrict, Submodule.map_comap_subtype]
  have hfin :
      Module.finrank ℝ ↥(D ⊓ LinearMap.ker L) =
        Module.finrank ℝ ↥(LinearMap.ker (L.domRestrict D)) := by
    -- The subtype embedding identifies the restricted kernel with the ambient kernel cut.
    rw [← hmap]
    exact Submodule.finrank_map_subtype_eq (R := ℝ) (p := D)
      (q := LinearMap.ker (L.domRestrict D))
  calc
    Module.finrank ℝ ↥(D ⊓ LinearMap.ker L) + 1
        = Module.finrank ℝ ↥(LinearMap.ker (L.domRestrict D)) + 1 := by
            rw [hfin]
    _ = Module.finrank ℝ ↥D := hdim

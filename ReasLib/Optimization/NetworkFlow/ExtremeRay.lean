module

public import ReasLib.Optimization.NetworkFlow.Circulation
public import ReasLib.Analysis.Convex.ExtremeRay

public section

namespace NetworkFlow

/-- The characteristic vector of a simple circuit generates an extreme ray of the real
circulation cone of a digraph with finitely many arcs. -/
theorem isExtremeRay_circuitCharacteristicVector
    {V A : Type} [Fintype A] (tail head : A → V) {C : Finset A}
    (hC : IsSimpleCircuit tail head C) :
    IsExtremeRayOfCone (circulationCone tail head) (circuitCharacteristicVector C) := by
  classical
  rw [isExtremeRayOfCone_iff]
  refine IsEdgeOf.of_convex_isExtreme (PointedCone.hull ℝ
    ({circuitCharacteristicVector C} : Set (A → ℝ))).convex ?_
    (singletonRayHullFinrankDirectionEqOneOfNeZero hC.characteristicVector_ne_zero)
  refine ⟨?_, ?_⟩
  · intro z hz
    change z ∈ Conic.ray ℝ (circuitCharacteristicVector C) at hz
    obtain ⟨μ, hμ, rfl⟩ := Conic.mem_ray_iff.mp hz
    exact smul_mem_circulationCone (circuitCharacteristicVector_mem_circulationCone hC) hμ
  · intro x hx y hy z hz hzseg
    change z ∈ Conic.ray ℝ (circuitCharacteristicVector C) at hz
    obtain ⟨μ, _, hz_eq⟩ := Conic.mem_ray_iff.mp hz
    obtain ⟨a, b, ha, hb, _, hcomb⟩ := hzseg
    have hx_nonneg := ((mem_circulationCone_iff tail head x).mp hx).nonneg
    have hy_nonneg := ((mem_circulationCone_iff tail head y).mp hy).nonneg
    -- Outside the circuit, both nonnegative summands have zero sum.
    have hsupp : ∀ e, e ∉ C → x e = 0 := by
      intro e he
      have hz_zero : z e = 0 := by
        rw [hz_eq]
        simp [Pi.smul_apply, circuitCharacteristicVector_apply, he]
      have hsum : a * x e + b * y e = 0 := by
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz_zero] using congrFun hcomb e
      have hax := ((add_eq_zero_iff_of_nonneg (mul_nonneg ha.le (hx_nonneg e))
        (mul_nonneg hb.le (hy_nonneg e))).mp hsum).1
      exact (mul_eq_zero.mp hax).resolve_left ha.ne'
    change x ∈ Conic.ray ℝ (circuitCharacteristicVector C)
    exact Conic.mem_ray_iff.mpr (eq_nonneg_smul_circuitCharacteristicVector_of_support hC hx hsupp)

/-- Every extreme-ray generator of the real circulation cone of a digraph with finitely many arcs
lies on the same ray as the characteristic vector of a simple circuit. -/
theorem exists_simpleCircuit_sameRay_of_isExtremeRay
    {V A : Type*} [Fintype A] (tail head : A → V) {x : A → ℝ}
    (hx : IsExtremeRayOfCone (circulationCone tail head) x) :
    ∃ C : Finset A, IsSimpleCircuit tail head C ∧
      SameRay ℝ x (circuitCharacteristicVector C) := by
  have hx_ne := extremeRay_ne_zero hx
  obtain ⟨C, μ, y, hC, hμ, hy, hdecomp, _⟩ :=
    exists_circuit_subtraction_of_ne_zero hx.mem hx_ne
  let z := μ • circuitCharacteristicVector C
  have hz : z ∈ circulationCone tail head :=
    smul_mem_circulationCone (circuitCharacteristicVector_mem_circulationCone hC) hμ.le
  have hhalf : (0 : ℝ) < 1 / 2 := half_pos zero_lt_one
  have hmid_hull : (1 / 2 : ℝ) • x ∈
      (PointedCone.hull ℝ ({x} : Set (A → ℝ)) : Set (A → ℝ)) :=
    Conic.mem_ray_iff.mpr ⟨1 / 2, hhalf.le, rfl⟩
  have hmid_seg : (1 / 2 : ℝ) • x ∈ openSegment ℝ y z := by
    refine ⟨1 / 2, 1 / 2, hhalf, hhalf, add_halves 1, ?_⟩
    calc
      (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z = (1 / 2 : ℝ) • (y + z) := (smul_add ..).symm
      _ = (1 / 2 : ℝ) • x := congrArg (fun v : A → ℝ ↦ (1 / 2 : ℝ) • v) hdecomp.symm
  have hz_hull := ((isExtremeRayOfCone_iff).mp hx).isExtreme.right_mem_of_mem_openSegment
    hy hz hmid_hull hmid_seg
  exact ⟨C, hC, (sameRay_of_mem_singletonRayHull hx_ne
    (mem_singletonRayHull_of_pos_smul_mem hμ hz_hull)).symm⟩

end NetworkFlow

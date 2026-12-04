/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

public import ReasLib.Optimization.FeasibleRegion
public import ReasLib.Analysis.Convex.RecessionCone.Set
import ReasLib.Analysis.Convex.MatrixPolyhedron.Recession
import ReasLib.Optimization.MixedInteger.Flattening

/-!
# Recession cones of rational mixed polyhedra

Concatenating the variable blocks turns the mixed matrix inequality into
one ordinary matrix inequality. For a nonempty rational mixed polyhedron,
a recession direction satisfies the homogeneous inequality obtained by
setting the right-hand side to zero.

Two nonempty systems with the same coefficient blocks therefore have
the same recession cone.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014),
  Section 4.12.
-/

public section

open scoped BigOperators Matrix MixedIntegerNotation

/-- Multiplying the mixed block matrix by `Fin.append x_int x_real`
recovers the separate integer and real contributions. -/
theorem mixedConstraintMatrix_ratCast_mulVec_append
    {r n p : ℕ}
    (Aint : Matrix (Fin r) (Fin n) ℚ)
    (Areal : Matrix (Fin r) (Fin p) ℚ)
    (xInt : Fin n → ℝ)
    (xReal : Fin p → ℝ) :
    (mixedConstraintMatrix Aint Areal).map (Rat.castHom ℝ) *ᵥ Fin.append xInt xReal =
      (Aint.map (Rat.castHom ℝ)) *ᵥ xInt + (Areal.map (Rat.castHom ℝ)) *ᵥ xReal := by
  rw [mixedConstraintMatrix_map, mixedConstraintMatrix_mulVec_append]

/-- For a nonempty rational mixed polyhedron, the recession cone is the
homogeneous system cut out by the common left-hand-side matrices. -/
theorem mem_recessionCone_rationalMixedPolyhedron_iff_of_nonempty
    {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℚ}
    {G : Matrix (Fin m) (Fin p) ℚ}
    {b : Fin m → ℚ}
    (hP_nonempty : Set.Nonempty (rational_mixed_polyhedron A G b))
    {d : MixedRealPoint n p} :
    d ∈ recessionCone ℝ (rational_mixed_polyhedron A G b) ↔
      (A.map (Rat.castHom ℝ)) *ᵥ d.1 + (G.map (Rat.castHom ℝ)) *ᵥ d.2 ≤ 0 := by
  let Aflat : Matrix (Fin m) (Fin (n + p)) ℚ := mixedConstraintMatrix A G
  let bflat : Fin m → ℝ := fun i ↦ (b i : ℝ)
  have hflat :
      Fin.appendEquiv n p '' rational_mixed_polyhedron A G b =
        primal_feasible_region (Aflat.map (Rat.castHom ℝ)) bflat := by
    ext u
    constructor
    · rintro ⟨xy, hxy, rfl⟩
      rw [mem_primal_feasible_region_iff]
      change (Aflat.map (Rat.castHom ℝ)) *ᵥ Fin.append xy.1 xy.2 ≤ bflat
      rw [mem_rational_mixed_polyhedron_iff] at hxy
      have hblock := mixedConstraintMatrix_ratCast_mulVec_append A G xy.1 xy.2
      exact hblock.symm ▸ (by simpa [bflat] using hxy)
    · intro hu
      refine ⟨(Fin.appendEquiv n p).symm u, ?_, ?_⟩
      · rw [mem_rational_mixed_polyhedron_iff]
        rw [mem_primal_feasible_region_iff] at hu
        change
          (A.map (Rat.castHom ℝ)) *ᵥ (fun i ↦ u (Fin.castAdd p i)) +
              (G.map (Rat.castHom ℝ)) *ᵥ (fun i ↦ u (Fin.natAdd n i)) ≤
            fun i ↦ (b i : ℝ)
        have hu_eq :
            Fin.append (fun i ↦ u (Fin.castAdd p i)) (fun i ↦ u (Fin.natAdd n i)) = u := by
          ext j
          refine Fin.addCases ?_ ?_ j
          · intro k
            simp
          · intro k
            simp
        have hu_append :
            (Aflat.map (Rat.castHom ℝ)) *ᵥ
                Fin.append (fun i ↦ u (Fin.castAdd p i)) (fun i ↦ u (Fin.natAdd n i)) ≤
              bflat := by
          rw [hu_eq]
          exact hu
        have hblock :=
          mixedConstraintMatrix_ratCast_mulVec_append A G (fun i ↦ u (Fin.castAdd p i))
            (fun i ↦ u (Fin.natAdd n i))
        exact hblock ▸ (by simpa [bflat] using hu_append)
      · exact (Fin.appendEquiv n p).apply_symm_apply u
  have hflat_nonempty :
      Set.Nonempty (primal_feasible_region (Aflat.map (Rat.castHom ℝ)) bflat) := by
    rcases hP_nonempty with ⟨xy, hxy⟩
    refine ⟨Fin.appendEquiv n p xy, ?_⟩
    rw [← hflat]
    exact Set.mem_image_of_mem (Fin.appendEquiv n p) hxy
  -- Flatten to an ordinary polyhedron, compute its recession cone, and rewrite back.
  calc
    d ∈ recessionCone ℝ (rational_mixed_polyhedron A G b) ↔
        Fin.appendEquiv n p d ∈
          recessionCone ℝ (Fin.appendEquiv n p '' rational_mixed_polyhedron A G b) := by
            symm
            exact mem_recessionCone_flatten_iff (Q := rational_mixed_polyhedron A G b) (d := d)
    _ ↔ (Aflat.map (Rat.castHom ℝ)) *ᵥ (Fin.appendEquiv n p d) ≤ 0 := by
          rw [hflat, polyhedron_recessionCone_eq_homogeneous_solution_set _ _ hflat_nonempty]
          <;> rfl
    _ ↔ (A.map (Rat.castHom ℝ)) *ᵥ d.1 + (G.map (Rat.castHom ℝ)) *ᵥ d.2 ≤ 0 := by
          constructor
          · intro hd'
            change (Aflat.map (Rat.castHom ℝ)) *ᵥ Fin.append d.1 d.2 ≤ 0 at hd'
            have hblock := mixedConstraintMatrix_ratCast_mulVec_append A G d.1 d.2
            exact hblock ▸ hd'
          · intro hd'
            change (Aflat.map (Rat.castHom ℝ)) *ᵥ Fin.append d.1 d.2 ≤ 0
            have hblock := mixedConstraintMatrix_ratCast_mulVec_append A G d.1 d.2
            exact hblock.symm ▸ hd'

/-- Two nonempty rational mixed polyhedra with the same left-hand-side
matrices share the same recession cone, regardless of their right-hand sides. -/
theorem recessionCone_rationalMixedPolyhedron_eq_of_rhs_of_nonempty
    {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℚ}
    {G : Matrix (Fin m) (Fin p) ℚ}
    {b b' : Fin m → ℚ}
    (hP_nonempty : Set.Nonempty (rational_mixed_polyhedron A G b))
    (hP'_nonempty : Set.Nonempty (rational_mixed_polyhedron A G b')) :
    recessionCone ℝ (rational_mixed_polyhedron A G b) =
      recessionCone ℝ (rational_mixed_polyhedron A G b') := by
  ext d
  -- Both recession cones are cut out by the same homogeneous left-hand-side system.
  rw [mem_recessionCone_rationalMixedPolyhedron_iff_of_nonempty
      (hP_nonempty := hP_nonempty) (d := d)]
  rw [mem_recessionCone_rationalMixedPolyhedron_iff_of_nonempty
      (hP_nonempty := hP'_nonempty) (d := d)]

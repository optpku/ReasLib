/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Qiming Dai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.RecessionCone.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Recession directions of the parabolic epigraph

The epigraph of the square function is closed and has the nonnegative
vertical ray as its recession cone. Projection onto the horizontal
coordinate sends this ray to zero, while the projected epigraph is the
whole real line. Thus a linear image can have additional recession
directions even when both sets are closed.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 9.
-/

public section

/-- The parabola set `{x | x1 ≥ x0^2}` is closed. -/
lemma isClosed_parabola :
    IsClosed {x : EuclideanSpace Real (Fin 2) | x 1 ≥ (x 0) ^ 2} := by
  have hcont0 : Continuous (fun x : EuclideanSpace Real (Fin 2) => x 0) := by
    simpa using
      (PiLp.continuous_apply (p := (2 : ENNReal)) (β := fun _ : Fin 2 => Real)
        (i := (0 : Fin 2)))
  have hcont1 : Continuous (fun x : EuclideanSpace Real (Fin 2) => x 1) := by
    simpa using
      (PiLp.continuous_apply (p := (2 : ENNReal)) (β := fun _ : Fin 2 => Real)
        (i := (1 : Fin 2)))
  have hcont_sq : Continuous (fun x : EuclideanSpace Real (Fin 2) => (x 0) ^ 2) := by
    simpa [pow_two] using! hcont0.mul hcont0
  simpa [ge_iff_le] using (isClosed_le hcont_sq hcont1)

/-- The projection of the parabola set onto the first coordinate is all of `ℝ`. -/
lemma image_parabola_eq_univ :
    let C : Set (EuclideanSpace Real (Fin 2)) := {x | x 1 ≥ (x 0) ^ 2}
    let A : EuclideanSpace Real (Fin 2) → EuclideanSpace Real (Fin 1) :=
      fun x =>
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm (fun _ : Fin 1 => x 0)
    A '' C = (Set.univ : Set (EuclideanSpace Real (Fin 1))) := by
  classical
  intro C A
  ext y
  constructor
  · intro _hy
    exact Set.mem_univ y
  · intro _hy
    let coords1 := EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)
    let μ : Real := coords1 y 0
    let x : EuclideanSpace Real (Fin 2) := !₂[μ, μ ^ 2]
    have hx0 : x 0 = μ := by simp [x]
    have hx1 : x 1 = μ ^ 2 := by simp [x]
    have hxC : x ∈ C := by
      simp [C, hx0, hx1]
    have hy_fun : coords1 y = fun _ : Fin 1 => μ := by
      ext i
      fin_cases i
      simp [μ]
    have hy_eq : coords1.symm (fun _ : Fin 1 => μ) = y := by
      simpa [hy_fun] using coords1.symm_apply_apply y
    have hAx : A x = y := by
      simpa [A, hx0] using! hy_eq
    exact ⟨x, hxC, hAx⟩

/-- The recession cone of the parabola is the vertical ray `{(0, z2) | z2 ≥ 0}`. -/
lemma recessionCone_parabola_eq :
    Set.rayRecessionCone ℝ {x : EuclideanSpace Real (Fin 2) | x 1 ≥ (x 0) ^ 2} =
      {z : EuclideanSpace Real (Fin 2) | z 0 = 0 ∧ 0 ≤ z 1} := by
  ext z
  constructor
  · intro hz
    have hz_prop : ∀ t : Real, 0 ≤ t → (t • z) 1 ≥ ((t • z) 0) ^ 2 := by
      intro t ht
      have hmem := hz (x := 0) (by simp) t ht
      simpa using hmem
    have hz0 : z 0 = 0 := by
      by_contra hz0ne
      have hz0sq_pos : 0 < (z 0) ^ 2 := by
        simpa [sq_pos_iff] using hz0ne
      by_cases hz1neg : z 1 < 0
      · have h1 := hz_prop 1 (by exact zero_le_one)
        have hz1ge : z 1 ≥ (z 0) ^ 2 := by simpa using h1
        have hz0sq_nonneg : 0 ≤ (z 0) ^ 2 := by
          exact sq_nonneg (z 0)
        linarith
      · have hz1_nonneg : 0 ≤ z 1 :=
          le_of_not_gt (by simpa using hz1neg)
        let t : Real := z 1 / (z 0) ^ 2 + 1
        have htpos : 0 < t := by
          have hz1_div_nonneg : 0 ≤ z 1 / (z 0) ^ 2 :=
            div_nonneg hz1_nonneg (le_of_lt hz0sq_pos)
          linarith
        have hineq := hz_prop t (le_of_lt htpos)
        have htne : t ≠ 0 := ne_of_gt htpos
        have hineq' : z 1 ≥ t * (z 0) ^ 2 := by
          have hineq' : t * z 1 ≥ t ^ 2 * (z 0) ^ 2 := by
            simpa [mul_pow] using hineq
          have hineq'' : (1 / t) * (t * z 1) ≥ (1 / t) * (t ^ 2 * (z 0) ^ 2) := by
            have hpos : 0 ≤ (1 / t) := by
              exact le_of_lt (by simpa using (inv_pos.mpr htpos))
            exact mul_le_mul_of_nonneg_left hineq' hpos
          field_simp [htne] at hineq''
          simpa [mul_comm, mul_left_comm, mul_assoc] using hineq''
        have hcontr : z 1 ≥ z 1 + (z 0) ^ 2 := by
          have ht_def : t * (z 0) ^ 2 = z 1 + (z 0) ^ 2 := by
            dsimp [t]
            field_simp [hz0ne]
          simpa [ht_def] using hineq'
        linarith
    have hz1_nonneg : 0 ≤ z 1 := by
      have h1 := hz_prop 1 (by exact zero_le_one)
      have hz1ge : z 1 ≥ (z 0) ^ 2 := by simpa using h1
      simpa [hz0] using hz1ge
    exact ⟨hz0, hz1_nonneg⟩
  · intro hz
    rcases hz with ⟨hz0, hz1_nonneg⟩
    intro x hx t ht
    have hx0 : (x + t • z) 0 = x 0 + t * z 0 := by simp
    have hx1 : (x + t • z) 1 = x 1 + t * z 1 := by simp
    have hsq : (x 0 + t * z 0) ^ 2 = (x 0) ^ 2 := by simp [hz0]
    have htz1_nonneg : 0 ≤ t * z 1 := mul_nonneg ht hz1_nonneg
    have hx1_ge : x 1 ≥ (x 0) ^ 2 := hx
    have hineq : x 1 + t * z 1 ≥ (x 0 + t * z 0) ^ 2 := by
      have : x 1 + t * z 1 ≥ x 1 := by linarith
      linarith [hx1_ge, hsq]
    have : (x + t • z) 1 ≥ ((x + t • z) 0) ^ 2 := by
      simpa [hx0, hx1] using hineq
    simpa using this

/-- The image of the recession cone under the projection is `{0}`. -/
lemma image_recessionCone_parabola_eq_singleton :
    let C : Set (EuclideanSpace Real (Fin 2)) := {x | x 1 ≥ (x 0) ^ 2}
    let A : EuclideanSpace Real (Fin 2) → EuclideanSpace Real (Fin 1) :=
      fun x =>
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm (fun _ : Fin 1 => x 0)
    A '' Set.rayRecessionCone ℝ C = ({0} : Set (EuclideanSpace Real (Fin 1))) := by
  classical
  intro C A
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hrec :
        Set.rayRecessionCone ℝ C =
          {z : EuclideanSpace Real (Fin 2) | z 0 = 0 ∧ 0 ≤ z 1} := by
      simpa [C] using recessionCone_parabola_eq
    have hz' : z 0 = 0 ∧ 0 ≤ z 1 := by
      have : z ∈ {z : EuclideanSpace Real (Fin 2) | z 0 = 0 ∧ 0 ≤ z 1} := by
        simpa [hrec] using hz
      simpa using this
    have hAz : A z = 0 := by
      ext i
      fin_cases i
      simp [A, hz'.1]
    simp [hAz]
  · intro hy
    have hy0 : y = 0 := by simpa using hy
    subst hy0
    refine ⟨0, ?_, ?_⟩
    · intro x hx t ht
      simpa using hx
    · ext i
      fin_cases i
      simp [A]

/-- The parabolic epigraph and its first-coordinate projection are both closed, but
the projected recession cone is only zero and the recession cone of the projection is the whole
target space. -/
lemma recessionCone_image_ne_image_recessionCone_parabola :
    let C : Set (EuclideanSpace Real (Fin 2)) := {x | x 1 ≥ (x 0) ^ 2}
    let A : EuclideanSpace Real (Fin 2) → EuclideanSpace Real (Fin 1) :=
      fun x =>
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm (fun _ : Fin 1 => x 0)
    IsClosed C ∧ IsClosed (A '' C) ∧
      Set.rayRecessionCone ℝ (A '' C) ≠ A '' Set.rayRecessionCone ℝ C := by
  classical
  let C : Set (EuclideanSpace Real (Fin 2)) := {x | x 1 ≥ (x 0) ^ 2}
  let A : EuclideanSpace Real (Fin 2) → EuclideanSpace Real (Fin 1) :=
    fun x =>
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm (fun _ : Fin 1 => x 0)
  have hCclosed : IsClosed C := by
    simpa [C] using isClosed_parabola
  have hAC : A '' C = (Set.univ : Set (EuclideanSpace Real (Fin 1))) := by
    simpa [C, A] using image_parabola_eq_univ
  have hACclosed : IsClosed (A '' C) := by
    simp [hAC]
  have hrec_univ : Set.rayRecessionCone ℝ (A '' C) =
      (Set.univ : Set (EuclideanSpace Real (Fin 1))) := by
    ext y
    constructor
    · intro _hy
      exact Set.mem_univ y
    · intro _hy x hx t ht
      simp [hAC]
  have hrec_image :
      A '' Set.rayRecessionCone ℝ C = ({0} : Set (EuclideanSpace Real (Fin 1))) := by
    simpa [C, A] using image_recessionCone_parabola_eq_singleton
  refine ⟨hCclosed, hACclosed, ?_⟩
  intro hEq
  have hv :
      (!₂[(1 : Real)] : EuclideanSpace Real (Fin 1)) ∈
        (Set.univ : Set (EuclideanSpace Real (Fin 1))) := by
    simp
  have hvrec :
      (!₂[(1 : Real)] : EuclideanSpace Real (Fin 1)) ∈
        Set.rayRecessionCone ℝ (A '' C) := by
    simpa [hrec_univ.symm] using hv
  have hvimage :
      (!₂[(1 : Real)] : EuclideanSpace Real (Fin 1)) ∈
        A '' Set.rayRecessionCone ℝ C := by
    rw [← hEq]
    exact hvrec
  have hv' :
      (!₂[(1 : Real)] : EuclideanSpace Real (Fin 1)) ∈
        ({0} : Set (EuclideanSpace Real (Fin 1))) := by
    rw [← hrec_image]
    exact hvimage
  have hv0 :
      (!₂[(1 : Real)] : EuclideanSpace Real (Fin 1)) = 0 := by
    exact (Set.mem_singleton_iff.mp hv')
  have h10 : (1 : Real) = 0 := by
    have h := congrArg (fun v : EuclideanSpace Real (Fin 1) => v 0) hv0
    simp at h
  linarith

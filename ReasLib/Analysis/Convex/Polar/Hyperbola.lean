/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yuhao Jiang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polar
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import ReasLib.Algebra.Order.Archimedean
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.Coordinates

/-!
# Unit polar of a shifted hyperbola hypograph

The unit polar of the region `x₀ ≤ 1 - √(1 + x₁²)` in the Euclidean
plane is the convex hull of the origin and the dual parabolic region
`b² + 1 ≤ 2a`, where `a` and `b` are the functional's coordinate values.
The functional with coordinates `(√5, 2)` gives a counterexample to
inclusion of the square-root region `a ≥ √(1 + b²)` in this polar.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 14.
-/

public section

/-- The square-root region `a ≥ √(1+b^2)` in the algebraic dual is
not contained in the unit polar of the shifted hyperbola hypograph. The functional
with coordinates `(√5, 2)` evaluates to more than one at the boundary point with second coordinate two. -/
lemma sqrtRegion_not_subset_polar_shiftedHyperbolaHypograph :
    let C₄ : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ≤ 1 - Real.sqrt (1 + (x 1) ^ 2)}
    let P : Set (Module.Dual ℝ (EuclideanSpace ℝ (Fin 2))) :=
      {φ |
        Real.sqrt (1 + (φ (EuclideanSpace.single 1 (1 : ℝ))) ^ 2) ≤
          φ (EuclideanSpace.single 0 (1 : ℝ))}
    ¬ P ⊆ polar (E := EuclideanSpace ℝ (Fin 2)) C₄ := by
  classical
  intro C₄ P hP
  -- Take `t = 2`, the point `x = (1 - √(1+t^2), t) ∈ C₄`, and the functional with coordinates
  -- `(√(1+t^2), t) ∈ P`.
  let t : ℝ := 2
  let x : EuclideanSpace ℝ (Fin 2) :=
    EuclideanSpace.single 0 (1 - Real.sqrt (1 + t ^ 2)) + EuclideanSpace.single 1 t
  let φ : Module.Dual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (Real.sqrt (1 + t ^ 2)) •
        (PiLp.proj (p := (2 : ENNReal)) (β := fun _ : Fin 2 => ℝ) (0 : Fin 2)).toLinearMap +
      t • (PiLp.proj (p := (2 : ENNReal)) (β := fun _ : Fin 2 => ℝ) (1 : Fin 2)).toLinearMap
  have hφP : φ ∈ P := by
    -- Unfold `P` and compute the two "coordinates" of `φ`.
    have hφ1 : φ (EuclideanSpace.single 1 (1 : ℝ)) = t := by
      simp [φ]
    have hφ0 : φ (EuclideanSpace.single 0 (1 : ℝ)) = Real.sqrt (1 + t ^ 2) := by
      simp [φ]
    -- The defining inequality is an equality for this `φ`.
    simp [P, hφ0, hφ1]
  have hxC : x ∈ C₄ := by
    -- Here we use the upper boundary of the hypograph, so the inequality holds by reflexivity.
    simp [C₄, x]
  have hφx_val : φ x = Real.sqrt (1 + t ^ 2) - 1 := by
    have hsqrt : 0 ≤ (1 + t ^ 2 : ℝ) := by nlinarith
    -- Expand the linear functional evaluation and simplify.
    simp [φ, x, sub_eq_add_neg]
    ring_nf
    simp [Real.sq_sqrt hsqrt]
    ring_nf
  have hφx_gt : (1 : ℝ) < φ x := by
    -- For `t = 2`, we have `φ x = √5 - 1 > 1`.
    have hsqrt5_gt2 : (2 : ℝ) < Real.sqrt 5 := by
      have h4lt5 : (4 : ℝ) < 5 := by norm_num
      have hsqrt : Real.sqrt (4 : ℝ) < Real.sqrt (5 : ℝ) := by
        exact Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 4) h4lt5
      have hsqrt4 : Real.sqrt (4 : ℝ) = (2 : ℝ) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      simpa [hsqrt4] using hsqrt
    have hEq : (1 + t ^ 2 : ℝ) = 5 := by norm_num [t]
    have hsqrt5_gt2' : (2 : ℝ) < Real.sqrt (1 + t ^ 2) := by
      simpa [hEq] using hsqrt5_gt2
    have hgt : (1 : ℝ) < Real.sqrt (1 + t ^ 2) - 1 := by linarith
    simpa [hφx_val] using hgt
  have hφpolar : φ ∈ polar (E := EuclideanSpace ℝ (Fin 2)) C₄ := hP hφP
  have hle : φ x ≤ 1 :=
    (mem_polar_iff (E := EuclideanSpace ℝ (Fin 2)) (C := C₄) (φ := φ)).1 hφpolar x hxC
  exact (not_lt_of_ge hle) hφx_gt

/-- The set `C₄ = {(ξ₁, ξ₂) | ξ₁ ≤ 1 - √(1+ξ₂^2)}`. -/
private noncomputable def shiftedHyperbolaHypograph : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ≤ 1 - Real.sqrt (1 + (x 1) ^ 2)}

/-- The parabola region `P₄ = {(a,b) | b^2 + 1 ≤ 2a}` in the dual space. -/
private noncomputable def dualParabolaRegion : Set (Module.Dual ℝ (EuclideanSpace ℝ (Fin 2))) :=
  {φ | (φ (EuclideanSpace.single 1 (1 : ℝ))) ^ 2 + 1 ≤ 2 * φ (EuclideanSpace.single 0 (1 : ℝ))}

/-- Coordinate expansion of a linear functional on `ℝ²`. -/
private lemma dual_apply_eq_two_coords
    (φ : Module.Dual ℝ (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    φ x = x 0 * φ (EuclideanSpace.single 0 (1 : ℝ)) + x 1 * φ (EuclideanSpace.single 1 (1 : ℝ)) := by
  classical
  simpa [Fin.sum_univ_two, add_assoc, add_comm, add_left_comm] using
    (EuclideanSpace.dual_apply_eq_sum_mul_single (φ := φ) (x := x))

/-- The basic inequality `|t| ≤ √(1+t^2)`. -/
private lemma abs_le_sqrt_one_add_sq (t : ℝ) : |t| ≤ Real.sqrt (1 + t ^ 2) := by
  have hy : 0 ≤ (1 + t ^ 2 : ℝ) := by nlinarith
  have hsq : (|t|) ^ 2 ≤ (1 + t ^ 2 : ℝ) := by
    -- `|t|^2 = t^2 ≤ 1+t^2`.
    simp [sq_abs]
  exact (Real.le_sqrt (abs_nonneg t) hy).2 hsq

/-- If `|b| ≤ a`, then `√(a^2-b^2) ≤ a √(1+t^2)-b t`. -/
private lemma sqrt_mul_sub_ge_sqrt_sub {a b t : ℝ} (hb : |b| ≤ a) :
    Real.sqrt (a ^ 2 - b ^ 2) ≤ a * Real.sqrt (1 + t ^ 2) - b * t := by
  have ha : 0 ≤ a := le_trans (abs_nonneg b) hb
  have hb' : b * t ≤ a * Real.sqrt (1 + t ^ 2) := by
    calc
      b * t ≤ |b * t| := le_abs_self _
      _ = |b| * |t| := by simp [abs_mul]
      _ ≤ a * |t| := by gcongr
      _ ≤ a * Real.sqrt (1 + t ^ 2) := by
            gcongr
            exact abs_le_sqrt_one_add_sq t
  have hy_nonneg : 0 ≤ a * Real.sqrt (1 + t ^ 2) - b * t := sub_nonneg.2 hb'
  have hs : 0 ≤ (1 + t ^ 2 : ℝ) := by nlinarith
  have hs_sq : (Real.sqrt (1 + t ^ 2)) ^ 2 = (1 + t ^ 2 : ℝ) := by
    simpa using Real.sq_sqrt hs
  have hidentity :
      (a * Real.sqrt (1 + t ^ 2) - b * t) ^ 2 =
        (a ^ 2 - b ^ 2) + (a * t - b * Real.sqrt (1 + t ^ 2)) ^ 2 := by
    ring_nf
    simp [hs_sq]
    ring_nf
  have hsq : a ^ 2 - b ^ 2 ≤ (a * Real.sqrt (1 + t ^ 2) - b * t) ^ 2 := by
    calc
      a ^ 2 - b ^ 2 ≤ (a ^ 2 - b ^ 2) + (a * t - b * Real.sqrt (1 + t ^ 2)) ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      _ = (a * Real.sqrt (1 + t ^ 2) - b * t) ^ 2 := by simpa using hidentity.symm
  exact (Real.sqrt_le_iff).2 ⟨hy_nonneg, hsq⟩

/-- The parabola region `P₄` is contained in the polar of `C₄`. -/
private lemma dualParabolaRegion_subset_polar :
    dualParabolaRegion ⊆ polar (E := EuclideanSpace ℝ (Fin 2)) shiftedHyperbolaHypograph := by
  classical
  intro φ hφ
  set a : ℝ := φ (EuclideanSpace.single 0 (1 : ℝ))
  set b : ℝ := φ (EuclideanSpace.single 1 (1 : ℝ))
  have ha : 0 ≤ a := by
    have : (b ^ 2 + 1 : ℝ) ≤ 2 * a := by simpa [dualParabolaRegion, a, b] using hφ
    nlinarith
  have hab : |b| ≤ a := by
    have hba : (b ^ 2 + 1 : ℝ) ≤ 2 * a := by simpa [dualParabolaRegion, a, b] using hφ
    have h2abs : (2 : ℝ) * |b| ≤ b ^ 2 + 1 := by
      have : 0 ≤ (|b| - 1) ^ 2 := sq_nonneg (|b| - 1)
      nlinarith [this, sq_abs b]
    linarith
  refine (mem_polar_iff (E := EuclideanSpace ℝ (Fin 2)) (C := shiftedHyperbolaHypograph) (φ := φ)).2 ?_
  intro x hx
  have hx0 : x 0 ≤ 1 - Real.sqrt (1 + (x 1) ^ 2) := by simpa [shiftedHyperbolaHypograph] using hx
  have hx0mul :
      x 0 * a ≤ (1 - Real.sqrt (1 + (x 1) ^ 2)) * a := by
    exact mul_le_mul_of_nonneg_right hx0 ha
  have hφx : φ x = x 0 * a + x 1 * b := by
    simpa [a, b] using (dual_apply_eq_two_coords (φ := φ) (x := x))
  have hkey : a - Real.sqrt (a ^ 2 - b ^ 2) ≤ 1 := by
    have hba : (b ^ 2 + 1 : ℝ) ≤ 2 * a := by simpa [dualParabolaRegion, a, b] using hφ
    by_cases ha1 : a ≤ 1
    · have : a - Real.sqrt (a ^ 2 - b ^ 2) ≤ a := sub_le_self _ (Real.sqrt_nonneg _)
      exact this.trans ha1
    · have ha1' : 1 ≤ a := le_of_not_ge ha1
      have hsq : (a - 1) ^ 2 ≤ a ^ 2 - b ^ 2 := by nlinarith [hba]
      have hnonneg : 0 ≤ a ^ 2 - b ^ 2 := by
        have hb2 : b ^ 2 ≤ a ^ 2 := by
          have hab2 : |b| ^ 2 ≤ a ^ 2 := by
            have : |b| * |b| ≤ a * a := mul_le_mul hab hab (abs_nonneg b) ha
            simpa [pow_two] using this
          simpa [sq_abs] using hab2
        nlinarith
      have hle : a - 1 ≤ Real.sqrt (a ^ 2 - b ^ 2) := by
        have ha1nonneg : 0 ≤ a - 1 := sub_nonneg.2 ha1'
        exact (Real.le_sqrt ha1nonneg hnonneg).2 hsq
      linarith
  have hbound :
      (1 - Real.sqrt (1 + (x 1) ^ 2)) * a + x 1 * b ≤ 1 := by
    have hsqrt_le :
        Real.sqrt (a ^ 2 - b ^ 2) ≤ a * Real.sqrt (1 + (x 1) ^ 2) - b * (x 1) :=
      sqrt_mul_sub_ge_sqrt_sub (a := a) (b := b) (t := x 1) hab
    have :
        (1 - Real.sqrt (1 + (x 1) ^ 2)) * a + x 1 * b ≤ a - Real.sqrt (a ^ 2 - b ^ 2) := by
      have hlin := sub_le_sub_left hsqrt_le a
      -- `ring` rewrites `a - (a*√(1+t^2) - b*t)` into `(1-√(1+t^2))*a + t*b`.
      -- (We keep it as `simp` + `ring` to avoid extra rewriting lemmas.)
      have :
          (1 - Real.sqrt (1 + (x 1) ^ 2)) * a + x 1 * b =
            a - (a * Real.sqrt (1 + (x 1) ^ 2) - b * (x 1)) := by
        ring
      -- Use the rewritten form of `hlin`.
      simpa [this] using hlin
    exact this.trans hkey
  calc
    φ x = x 0 * a + x 1 * b := hφx
    _ ≤ (1 - Real.sqrt (1 + (x 1) ^ 2)) * a + x 1 * b := by gcongr
    _ ≤ 1 := hbound

/-- The inclusion `conv(P₄ ∪ {0}) ⊆ C₄^∘`. -/
private lemma convexHull_dualParabolaRegion_union_zero_subset_polar :
    convexHull ℝ (dualParabolaRegion ∪ {0}) ⊆
      polar (E := EuclideanSpace ℝ (Fin 2)) shiftedHyperbolaHypograph := by
  have h0polar :
      (0 : Module.Dual ℝ (EuclideanSpace ℝ (Fin 2))) ∈
        polar (E := EuclideanSpace ℝ (Fin 2)) shiftedHyperbolaHypograph := by
    refine (mem_polar_iff (E := EuclideanSpace ℝ (Fin 2)) (C := shiftedHyperbolaHypograph) (φ := 0)).2 ?_
    intro x hx
    simp
  refine convexHull_min ?_ (convex_polar (E := EuclideanSpace ℝ (Fin 2)) shiftedHyperbolaHypograph)
  intro φ hφ
  rcases hφ with hφ | hφ
  · exact dualParabolaRegion_subset_polar hφ
  · have : φ = (0 : Module.Dual ℝ (EuclideanSpace ℝ (Fin 2))) := by simpa using hφ
    subst this
    simpa using h0polar

/-- A linear functional on `ℝ²` is determined by its values on the standard basis. -/
private lemma dual_eq_zero_of_two_coords_eq_zero
    (φ : Module.Dual ℝ (EuclideanSpace ℝ (Fin 2)))
    (h0 : φ (EuclideanSpace.single 0 (1 : ℝ)) = 0) (h1 : φ (EuclideanSpace.single 1 (1 : ℝ)) = 0) :
    φ = 0 := by
  ext x
  have hx := dual_apply_eq_two_coords (φ := φ) (x := x)
  simpa [h0, h1] using hx

/-- A convenient estimate: for `n ≥ 1`, `√(1+n^2) - n ≤ 1/n`. -/
private lemma sqrt_one_add_sq_sub_nat_le_inv_nat (n : ℕ) (hn : 1 ≤ n) :
    Real.sqrt (1 + (n : ℝ) ^ 2) - (n : ℝ) ≤ 1 / (n : ℝ) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    have hn' : (0 : ℕ) < n := lt_of_lt_of_le Nat.zero_lt_one hn
    exact_mod_cast hn'
  have hden_pos : 0 < Real.sqrt (1 + (n : ℝ) ^ 2) + (n : ℝ) := by
    have : 0 ≤ Real.sqrt (1 + (n : ℝ) ^ 2) := Real.sqrt_nonneg _
    linarith
  have hrat :
      Real.sqrt (1 + (n : ℝ) ^ 2) - (n : ℝ) =
        1 / (Real.sqrt (1 + (n : ℝ) ^ 2) + (n : ℝ)) := by
    have hx0 : 0 ≤ (1 + (n : ℝ) ^ 2 : ℝ) := by nlinarith
    have hmul :
        (Real.sqrt (1 + (n : ℝ) ^ 2) - (n : ℝ)) *
            (Real.sqrt (1 + (n : ℝ) ^ 2) + (n : ℝ)) = 1 := by
      -- Rationalization: `(√u - n)(√u + n) = u - n^2 = 1`.
      have hsq :
          Real.sqrt (1 + (n : ℝ) ^ 2) * Real.sqrt (1 + (n : ℝ) ^ 2) =
            (1 + (n : ℝ) ^ 2 : ℝ) := by
        simpa using (Real.mul_self_sqrt hx0)
      calc
        (Real.sqrt (1 + (n : ℝ) ^ 2) - (n : ℝ)) *
              (Real.sqrt (1 + (n : ℝ) ^ 2) + (n : ℝ))
            = Real.sqrt (1 + (n : ℝ) ^ 2) * Real.sqrt (1 + (n : ℝ) ^ 2) - (n : ℝ) ^ 2 := by
                ring
        _ = (1 + (n : ℝ) ^ 2 : ℝ) - (n : ℝ) ^ 2 := by simp [hsq]
        _ = 1 := by ring
    calc
      Real.sqrt (1 + (n : ℝ) ^ 2) - (n : ℝ)
          = ((Real.sqrt (1 + (n : ℝ) ^ 2) - (n : ℝ)) *
              (Real.sqrt (1 + (n : ℝ) ^ 2) + (n : ℝ))) /
              (Real.sqrt (1 + (n : ℝ) ^ 2) + (n : ℝ)) := by
              field_simp [ne_of_gt hden_pos]
      _ = 1 / (Real.sqrt (1 + (n : ℝ) ^ 2) + (n : ℝ)) := by simp [hmul]
  have hn_le_den : (n : ℝ) ≤ Real.sqrt (1 + (n : ℝ) ^ 2) + (n : ℝ) :=
    le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hden_inv_le : (Real.sqrt (1 + (n : ℝ) ^ 2) + (n : ℝ))⁻¹ ≤ (n : ℝ)⁻¹ :=
    inv_anti₀ hn0 hn_le_den
  -- Convert `inv`-bounds back to `/`.
  simpa [one_div, hrat] using hden_inv_le

/-- For `0 ≤ a` and `b^2 < a^2`, the choice `t = b / √(a^2-b^2)` attains the minimum in the
expression `a * √(1+t^2) - b * t`. -/
private lemma sqrt_mul_sub_at_minimizer {a b : ℝ} (ha : 0 ≤ a) (hba : b ^ 2 < a ^ 2) :
    let t : ℝ := b / Real.sqrt (a ^ 2 - b ^ 2)
    a * Real.sqrt (1 + t ^ 2) - b * t = Real.sqrt (a ^ 2 - b ^ 2) := by
  classical
  dsimp
  set D : ℝ := a ^ 2 - b ^ 2
  have hDpos : 0 < D := by
    have : b ^ 2 < a ^ 2 := hba
    simpa [D] using sub_pos.2 this
  have hD0 : 0 ≤ D := le_of_lt hDpos
  set s : ℝ := Real.sqrt D with hs
  have hspos : 0 < s := by simpa [hs] using (Real.sqrt_pos.2 hDpos)
  have hsne : s ≠ 0 := ne_of_gt hspos
  have hs_sq : s ^ 2 = D := by simpa [hs] using (Real.sq_sqrt hD0)
  have hsD : Real.sqrt (a ^ 2 - b ^ 2) = s := by simpa [D] using hs.symm
  set t : ℝ := b / s
  have ht : b / Real.sqrt (a ^ 2 - b ^ 2) = t := by
    calc
      b / Real.sqrt (a ^ 2 - b ^ 2) = b / s := by simp [hsD]
      _ = t := by simp [t]
  have hsqrt :
      Real.sqrt (1 + t ^ 2) = a / s := by
    have hx : 0 ≤ (1 + t ^ 2 : ℝ) := by nlinarith
    have hy : 0 ≤ a / s := div_nonneg ha (le_of_lt hspos)
    refine (Real.sqrt_eq_iff_mul_self_eq hx hy).2 ?_
    -- Clear denominators; this reduces to `s^2 + b^2 = a^2`.
    have : (1 + t ^ 2 : ℝ) = (a / s) * (a / s) := by
      simp [t]
      field_simp [hsne]
      -- After clearing denominators, use `s^2 = a^2 - b^2`.
      nlinarith [hs_sq]
    simpa using this
  have hcalc : a * Real.sqrt (1 + t ^ 2) - b * t = s := by
    calc
      a * Real.sqrt (1 + t ^ 2) - b * t
          = a * (a / s) - b * (b / s) := by simp [t, hsqrt]
      _ = (a ^ 2 - b ^ 2) / s := by
            field_simp [hsne]
      _ = D / s := by simp [D]
      _ = s := by
            have : D = s ^ 2 := hs_sq.symm
            simp [this, pow_two, hsne]
  simpa [ht, hsD] using hcalc

/-- A functional in the hypograph polar satisfies `0 ≤ a` and `|b| ≤ a`. If additionally
`1 ≤ a`, its coordinates lie in the dual parabola region. -/
private lemma coords_of_mem_polar_shiftedHyperbolaHypograph
    {φ : Module.Dual ℝ (EuclideanSpace ℝ (Fin 2))}
    (hφ : φ ∈ polar (E := EuclideanSpace ℝ (Fin 2)) shiftedHyperbolaHypograph) :
    0 ≤ φ (EuclideanSpace.single 0 (1 : ℝ)) ∧
      |φ (EuclideanSpace.single 1 (1 : ℝ))| ≤ φ (EuclideanSpace.single 0 (1 : ℝ)) ∧
        (1 ≤ φ (EuclideanSpace.single 0 (1 : ℝ)) → (φ (EuclideanSpace.single 1 (1 : ℝ))) ^ 2 + 1 ≤ 2 * φ (EuclideanSpace.single 0 (1 : ℝ))) := by
  set a : ℝ := φ (EuclideanSpace.single 0 (1 : ℝ))
  set b : ℝ := φ (EuclideanSpace.single 1 (1 : ℝ))
  have hle : ∀ x, x ∈ shiftedHyperbolaHypograph → φ x ≤ 1 :=
    (mem_polar_iff (E := EuclideanSpace ℝ (Fin 2)) (C := shiftedHyperbolaHypograph) (φ := φ)).1 hφ
  have ha : 0 ≤ a := by
    -- Test points `(-n,0) ∈ C₄` to force `a ≥ 0`.
    have hbound : ∀ n : ℕ, (n : ℝ) * (-a) ≤ 1 := by
      intro n
      let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (-(n : ℝ))
      have hx : x ∈ shiftedHyperbolaHypograph := by
        -- `x 0 = -n ≤ 0 = 1 - √(1+0)`.
        simp [shiftedHyperbolaHypograph, x]
      have hxle : φ x ≤ 1 := hle x hx
      have hxval : φ x = (n : ℝ) * (-a) := by
        -- Expand `φ x` in coordinates (avoid `simp` loops on coordinate expansions).
        have hxval' := dual_apply_eq_two_coords (φ := φ) (x := x)
        simpa [x, a, mul_assoc, mul_left_comm, mul_comm] using hxval'
      simpa [hxval] using hxle
    have : (-a) ≤ 0 := nonpos_of_forall_nsmul_le (-a) 1 (by simpa only [nsmul_eq_mul] using hbound)
    linarith
  have hb_le_a : b ≤ a := by
    -- Use points `(1-√(1+n^2), n) ∈ C₄`.
    have hbound : ∀ n : ℕ, (n : ℝ) * (b - a) ≤ 1 := by
      intro n
      let t : ℝ := (n : ℝ)
      let x : EuclideanSpace ℝ (Fin 2) :=
        EuclideanSpace.single 0 (1 - Real.sqrt (1 + t ^ 2)) + EuclideanSpace.single 1 t
      have hx : x ∈ shiftedHyperbolaHypograph := by simp [shiftedHyperbolaHypograph, x]
      have hxle : φ x ≤ 1 := hle x hx
      have hxval : φ x = (1 - Real.sqrt (1 + t ^ 2)) * a + t * b := by
        simpa [a, b, x] using (dual_apply_eq_two_coords (φ := φ) (x := x))
      -- Use `1 - √(1+t^2) ≥ -t` (since `√(1+t^2) ≤ t+1`) to lower-bound `φ x`.
      have ht0 : 0 ≤ t := by simp [t]
      have hsqrt_le : Real.sqrt (1 + t ^ 2) ≤ t + 1 := by
        have hpos : 0 ≤ t + 1 := by linarith
        have hsq : (1 + t ^ 2 : ℝ) ≤ (t + 1) ^ 2 := by nlinarith
        exact (Real.sqrt_le_iff).2 ⟨hpos, hsq⟩
      have h1 : (-t) ≤ 1 - Real.sqrt (1 + t ^ 2) := by linarith
      have hmul : (-t) * a ≤ (1 - Real.sqrt (1 + t ^ 2)) * a :=
        mul_le_mul_of_nonneg_right h1 ha
      have hlin : t * (b - a) ≤ (1 - Real.sqrt (1 + t ^ 2)) * a + t * b := by
        calc
          t * (b - a) = (-t) * a + t * b := by ring
          _ ≤ (1 - Real.sqrt (1 + t ^ 2)) * a + t * b := by
                have h := add_le_add_right hmul (t * b)
                simpa [add_assoc, add_left_comm, add_comm] using h
      have hxle' : (1 - Real.sqrt (1 + t ^ 2)) * a + t * b ≤ 1 := by
        simpa [hxval] using hxle
      simpa [t] using (hlin.trans hxle')
    have : b - a ≤ 0 := nonpos_of_forall_nsmul_le (b - a) 1 (by simpa only [nsmul_eq_mul] using hbound)
    linarith
  have hb_ge_neg_a : -a ≤ b := by
    -- Use points `(1-√(1+n^2), -n) ∈ C₄`.
    have hbound : ∀ n : ℕ, (n : ℝ) * (-b - a) ≤ 1 := by
      intro n
      let t : ℝ := (n : ℝ)
      let x : EuclideanSpace ℝ (Fin 2) :=
        EuclideanSpace.single 0 (1 - Real.sqrt (1 + t ^ 2)) + EuclideanSpace.single 1 (-t)
      have hx : x ∈ shiftedHyperbolaHypograph := by simp [shiftedHyperbolaHypograph, x]
      have hxle : φ x ≤ 1 := hle x hx
      have hxval : φ x = (1 - Real.sqrt (1 + t ^ 2)) * a + (-t) * b := by
        simpa [a, b, x] using (dual_apply_eq_two_coords (φ := φ) (x := x))
      have ht0 : 0 ≤ t := by simp [t]
      have hsqrt_le : Real.sqrt (1 + t ^ 2) ≤ t + 1 := by
        have hpos : 0 ≤ t + 1 := by linarith
        have hsq : (1 + t ^ 2 : ℝ) ≤ (t + 1) ^ 2 := by nlinarith
        exact (Real.sqrt_le_iff).2 ⟨hpos, hsq⟩
      have h1 : (-t) ≤ 1 - Real.sqrt (1 + t ^ 2) := by linarith
      have hmul : (-t) * a ≤ (1 - Real.sqrt (1 + t ^ 2)) * a :=
        mul_le_mul_of_nonneg_right h1 ha
      have hlin : t * (-b - a) ≤ (1 - Real.sqrt (1 + t ^ 2)) * a + (-t) * b := by
        calc
          t * (-b - a) = (-t) * a + (-t) * b := by ring
          _ ≤ (1 - Real.sqrt (1 + t ^ 2)) * a + (-t) * b := by
                have h := add_le_add_right hmul ((-t) * b)
                simpa [add_assoc, add_left_comm, add_comm] using h
      have hxle' : (1 - Real.sqrt (1 + t ^ 2)) * a + (-t) * b ≤ 1 := by
        simpa [hxval] using hxle
      simpa [t] using (hlin.trans hxle')
    have : -b - a ≤ 0 := nonpos_of_forall_nsmul_le (-b - a) 1 (by simpa only [nsmul_eq_mul] using hbound)
    linarith
  have habs : |b| ≤ a := abs_le.2 ⟨hb_ge_neg_a, hb_le_a⟩
  refine ⟨by simpa [a] using ha, by simpa [a, b] using habs, ?_⟩
  intro ha1
  have hb2le : b ^ 2 ≤ a ^ 2 := by
    have habs_mul : |b| * |b| ≤ a * a := mul_le_mul habs habs (abs_nonneg _) ha
    simpa [pow_two, sq_abs] using habs_mul
  by_cases hEq : b ^ 2 = a ^ 2
  · -- Degenerate case `|b| = a`: use a discrete approximation to force `a = 1`.
    have hbpm : b = a ∨ b = -a := by
      have := sq_eq_sq_iff_eq_or_eq_neg.1 (by simpa [pow_two] using hEq)
      simpa [pow_two] using this
    have hbound : ∀ n : ℕ, (n : ℝ) * (a - 1) ≤ a := by
      intro n
      cases n with
      | zero =>
          simpa using (show (0 : ℝ) ≤ a from ha)
      | succ n =>
          have hn' : (1 : ℕ) ≤ Nat.succ n := Nat.succ_le_succ (Nat.zero_le n)
          have hn0 : (0 : ℝ) < (Nat.succ n : ℝ) := by
            exact_mod_cast (Nat.succ_pos n)
          -- Use the polar inequality on the boundary point with `t = n` or `t = -n`.
          have hstep :
              a - 1 ≤ a * (Real.sqrt (1 + (Nat.succ n : ℝ) ^ 2) - (Nat.succ n : ℝ)) := by
            rcases hbpm with hb | hb
            · -- `b = a`, take `t = n`.
              let t : ℝ := (Nat.succ n : ℝ)
              let x : EuclideanSpace ℝ (Fin 2) :=
                EuclideanSpace.single 0 (1 - Real.sqrt (1 + t ^ 2)) + EuclideanSpace.single 1 t
              have hx : x ∈ shiftedHyperbolaHypograph := by simp [shiftedHyperbolaHypograph, x]
              have hxle : φ x ≤ 1 := hle x hx
              have hxval : φ x = (1 - Real.sqrt (1 + t ^ 2)) * a + t * b := by
                simpa [a, b, x] using (dual_apply_eq_two_coords (φ := φ) (x := x))
              have hxle' : (1 - Real.sqrt (1 + t ^ 2)) * a + t * b ≤ 1 := by
                simpa [hxval] using hxle
              have : a - 1 ≤ a * Real.sqrt (1 + t ^ 2) - b * t := by linarith
              simpa [hb, t, sub_eq_add_neg, mul_add, add_mul, mul_assoc, mul_left_comm, mul_comm] using this
            · -- `b = -a`, take `t = -n`.
              let t : ℝ := (Nat.succ n : ℝ)
              let x : EuclideanSpace ℝ (Fin 2) :=
                EuclideanSpace.single 0 (1 - Real.sqrt (1 + t ^ 2)) + EuclideanSpace.single 1 (-t)
              have hx : x ∈ shiftedHyperbolaHypograph := by simp [shiftedHyperbolaHypograph, x]
              have hxle : φ x ≤ 1 := hle x hx
              have hxval : φ x = (1 - Real.sqrt (1 + t ^ 2)) * a + (-t) * b := by
                simpa [a, b, x] using (dual_apply_eq_two_coords (φ := φ) (x := x))
              have hxle' : (1 - Real.sqrt (1 + t ^ 2)) * a + (-t) * b ≤ 1 := by
                simpa [hxval] using hxle
              have : a - 1 ≤ a * Real.sqrt (1 + t ^ 2) - b * (-t) := by linarith
              simpa [hb, t, sub_eq_add_neg, mul_add, add_mul, mul_assoc, mul_left_comm, mul_comm] using this
          have hsqrt_sub_le :
              Real.sqrt (1 + (Nat.succ n : ℝ) ^ 2) - (Nat.succ n : ℝ) ≤
                1 / (Nat.succ n : ℝ) :=
            sqrt_one_add_sq_sub_nat_le_inv_nat (n := Nat.succ n) hn'
          have hmul_le_one :
              (Nat.succ n : ℝ) *
                  (Real.sqrt (1 + (Nat.succ n : ℝ) ^ 2) - (Nat.succ n : ℝ)) ≤ 1 := by
            have hn0' : (0 : ℝ) < (n : ℝ) + 1 := by simpa [Nat.cast_succ] using hn0
            have hn0ne' : (n : ℝ) + 1 ≠ 0 := ne_of_gt hn0'
            have := mul_le_mul_of_nonneg_left hsqrt_sub_le (le_of_lt hn0)
            simpa [one_div, Nat.cast_succ, hn0ne'] using this
          have hmul :
              (Nat.succ n : ℝ) * (a - 1) ≤ a * ((Nat.succ n : ℝ) *
                (Real.sqrt (1 + (Nat.succ n : ℝ) ^ 2) - (Nat.succ n : ℝ))) := by
            have hmul' := mul_le_mul_of_nonneg_left hstep (le_of_lt hn0)
            -- Reassociate to match `a * (n * ...)`.
            simpa [mul_assoc, mul_left_comm, mul_comm] using hmul'
          have : (Nat.succ n : ℝ) * (a - 1) ≤ a := by
            have := (mul_le_mul_of_nonneg_left hmul_le_one ha)
            -- `a * (n*(...)) ≤ a`.
            have hA : a * ((Nat.succ n : ℝ) *
                (Real.sqrt (1 + (Nat.succ n : ℝ) ^ 2) - (Nat.succ n : ℝ))) ≤ a := by
              simpa [mul_one] using this
            exact hmul.trans hA
          simpa using this
    have ha_le_one : a ≤ 1 := by
      have : a - 1 ≤ 0 := nonpos_of_forall_nsmul_le (a - 1) a (by simpa only [nsmul_eq_mul] using hbound)
      linarith
    have ha_eq_one : a = 1 := le_antisymm ha_le_one ha1
    -- Conclude `b^2 + 1 ≤ 2a` from `a=1` and `b^2=a^2`.
    have hb2 : b ^ 2 = 1 := by simpa [ha_eq_one] using hEq
    nlinarith [ha_eq_one, hb2]
  · -- Strict case: choose `t = b / √(a^2-b^2)` and compute the sharp bound.
    have hlt : b ^ 2 < a ^ 2 := lt_of_le_of_ne hb2le hEq
    have hDpos : 0 < a ^ 2 - b ^ 2 := sub_pos.2 hlt
    let t : ℝ := b / Real.sqrt (a ^ 2 - b ^ 2)
    let x : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single 0 (1 - Real.sqrt (1 + t ^ 2)) + EuclideanSpace.single 1 t
    have hx : x ∈ shiftedHyperbolaHypograph := by simp [shiftedHyperbolaHypograph, x]
    have hxle : φ x ≤ 1 := hle x hx
    have hxval : φ x = (1 - Real.sqrt (1 + t ^ 2)) * a + t * b := by
      simpa [a, b, x] using (dual_apply_eq_two_coords (φ := φ) (x := x))
    have hxle' : (1 - Real.sqrt (1 + t ^ 2)) * a + t * b ≤ 1 := by
      simpa [hxval] using hxle
    have hmain : a - 1 ≤ Real.sqrt (a ^ 2 - b ^ 2) := by
      have : a - 1 ≤ a * Real.sqrt (1 + t ^ 2) - b * t := by linarith
      have htval :
          a * Real.sqrt (1 + t ^ 2) - b * t = Real.sqrt (a ^ 2 - b ^ 2) := by
        simpa [t] using (sqrt_mul_sub_at_minimizer (a := a) (b := b) ha hlt)
      simpa [htval] using this
    have hsq : (a - 1) ^ 2 ≤ a ^ 2 - b ^ 2 := by
      have hnonneg : 0 ≤ a ^ 2 - b ^ 2 := le_of_lt hDpos
      have ha1nonneg : 0 ≤ a - 1 := sub_nonneg.2 ha1
      exact (Real.le_sqrt ha1nonneg hnonneg).1 hmain
    nlinarith

/-- Every functional in the hypograph polar lies in the convex hull of the dual parabola region and zero. -/
private lemma polar_subset_convexHull_dualParabolaRegion_union_zero :
    polar (E := EuclideanSpace ℝ (Fin 2)) shiftedHyperbolaHypograph ⊆ convexHull ℝ (dualParabolaRegion ∪ {0}) := by
  intro φ hφ
  have hcoord := coords_of_mem_polar_shiftedHyperbolaHypograph (φ := φ) hφ
  have ha0 : 0 ≤ φ (EuclideanSpace.single 0 (1 : ℝ)) := hcoord.1
  have habs : |φ (EuclideanSpace.single 1 (1 : ℝ))| ≤ φ (EuclideanSpace.single 0 (1 : ℝ)) := hcoord.2.1
  by_cases ha : φ (EuclideanSpace.single 0 (1 : ℝ)) = 0
  · have hb0 : φ (EuclideanSpace.single 1 (1 : ℝ)) = 0 := by
      have : |φ (EuclideanSpace.single 1 (1 : ℝ))| ≤ 0 := by simpa [ha] using habs
      exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
    have hφ0 : φ = 0 :=
      dual_eq_zero_of_two_coords_eq_zero (φ := φ) ha hb0
    subst hφ0
    exact (subset_convexHull ℝ (dualParabolaRegion ∪ {0})) (by simp)
  · have ha_pos : 0 < φ (EuclideanSpace.single 0 (1 : ℝ)) := lt_of_le_of_ne ha0 (Ne.symm ha)
    by_cases ha1 : φ (EuclideanSpace.single 0 (1 : ℝ)) ≤ 1
    · -- Rescale to land in `P₄`, then use convexity of the convex hull.
      let s : ℝ := φ (EuclideanSpace.single 0 (1 : ℝ))
      let ψ : Module.Dual ℝ (EuclideanSpace ℝ (Fin 2)) := (1 / s) • φ
      have hs0 : 0 ≤ s := ha0
      have hs1 : s ≤ 1 := ha1
      have hsne : s ≠ 0 := by simpa [s] using ha
      have hψ0 : ψ (EuclideanSpace.single 0 (1 : ℝ)) = 1 := by
        simp [ψ, s, LinearMap.smul_apply, smul_eq_mul, hsne]
      have hψ1_abs : |ψ (EuclideanSpace.single 1 (1 : ℝ))| ≤ 1 := by
        have hspos : 0 < s := by simpa [s] using ha_pos
        have hs0 : 0 ≤ s := le_of_lt hspos
        have hinv_nonneg : 0 ≤ (1 / s) := one_div_nonneg.2 hs0
        have habs_s : |φ (EuclideanSpace.single 1 (1 : ℝ))| ≤ s := by simpa [s] using habs
        have hmul := mul_le_mul_of_nonneg_left habs_s hinv_nonneg
        have hmul' : (1 / s) * |φ (EuclideanSpace.single 1 (1 : ℝ))| ≤ 1 := by
          simpa [one_div, hspos.ne', mul_assoc] using hmul
        have habsψ : |ψ (EuclideanSpace.single 1 (1 : ℝ))| = (1 / s) * |φ (EuclideanSpace.single 1 (1 : ℝ))| := by
          have hψ :
              ψ (EuclideanSpace.single 1 (1 : ℝ)) = (1 / s) * φ (EuclideanSpace.single 1 (1 : ℝ)) := by
            simp [ψ, LinearMap.smul_apply, smul_eq_mul]
          calc
            |ψ (EuclideanSpace.single 1 (1 : ℝ))| = |(1 / s) * φ (EuclideanSpace.single 1 (1 : ℝ))| := by simp [hψ]
            _ = |(1 / s)| * |φ (EuclideanSpace.single 1 (1 : ℝ))| := by simp [abs_mul]
            _ = (1 / s) * |φ (EuclideanSpace.single 1 (1 : ℝ))| := by
                  have habs_inv : |(1 / s)| = (1 / s) := abs_of_nonneg hinv_nonneg
                  rw [habs_inv]
        simpa [habsψ] using hmul'
      have hψP : ψ ∈ dualParabolaRegion := by
        have hsq : (ψ (EuclideanSpace.single 1 (1 : ℝ))) ^ 2 ≤ 1 := by
          have habs' : |ψ (EuclideanSpace.single 1 (1 : ℝ))| ≤ |(1 : ℝ)| := by simpa using hψ1_abs
          have := (sq_le_sq).2 habs'
          simpa [pow_two] using this
        have : (ψ (EuclideanSpace.single 1 (1 : ℝ))) ^ 2 + 1 ≤ 2 * ψ (EuclideanSpace.single 0 (1 : ℝ)) := by
          -- Here `ψ e0 = 1`.
          nlinarith [hsq, hψ0]
        simpa [dualParabolaRegion] using this
      have h0mem :
          (0 : Module.Dual ℝ (EuclideanSpace ℝ (Fin 2))) ∈
            convexHull ℝ (dualParabolaRegion ∪ {0}) :=
        (subset_convexHull ℝ (dualParabolaRegion ∪ {0})) (by simp)
      have hψmem : ψ ∈ convexHull ℝ (dualParabolaRegion ∪ {0}) :=
        (subset_convexHull ℝ (dualParabolaRegion ∪ {0})) (by
          left; exact hψP)
      have hconv :
          Convex ℝ (convexHull ℝ (dualParabolaRegion ∪ {0})) :=
        convex_convexHull ℝ (dualParabolaRegion ∪ {0})
      have hcomb :
          s • ψ + (1 - s) • (0 : Module.Dual ℝ (EuclideanSpace ℝ (Fin 2))) ∈
            convexHull ℝ (dualParabolaRegion ∪ {0}) :=
        hconv hψmem h0mem hs0 (by nlinarith) (by nlinarith)
      have hφ_eq : s • ψ = φ := by
        simp [ψ, s, hsne, smul_smul]
      have hcomb' : s • ψ ∈ convexHull ℝ (dualParabolaRegion ∪ {0}) := by
        simpa using hcomb
      simpa [hφ_eq] using hcomb'
    · -- If `1 ≤ a`, then `φ ∈ P₄`.
      have ha1' : 1 ≤ φ (EuclideanSpace.single 0 (1 : ℝ)) := le_of_not_ge ha1
      have hP : (φ (EuclideanSpace.single 1 (1 : ℝ))) ^ 2 + 1 ≤ 2 * φ (EuclideanSpace.single 0 (1 : ℝ)) := hcoord.2.2 ha1'
      have : φ ∈ dualParabolaRegion := by simpa [dualParabolaRegion] using hP
      exact (subset_convexHull ℝ (dualParabolaRegion ∪ {0})) (by left; exact this)

/-- The unit polar of the hypograph `x₀ ≤ 1 - √(1+x₁^2)` is the convex
hull of zero and the algebraic dual parabola region `b^2 + 1 ≤ 2a`, where
`a` and `b` are the values of a functional on the coordinate vectors. -/
theorem polar_shiftedHyperbolaHypograph_eq_convexHull :
    let C₄ : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ≤ 1 - Real.sqrt (1 + (x 1) ^ 2)}
    let P₄ : Set (Module.Dual ℝ (EuclideanSpace ℝ (Fin 2))) :=
      {φ |
        (φ (EuclideanSpace.single 1 (1 : ℝ))) ^ 2 + 1 ≤
          2 * φ (EuclideanSpace.single 0 (1 : ℝ))}
    polar (E := EuclideanSpace ℝ (Fin 2)) C₄ = convexHull ℝ (P₄ ∪ {0}) := by
  classical
  have h :
      polar (E := EuclideanSpace ℝ (Fin 2)) shiftedHyperbolaHypograph =
        convexHull ℝ (dualParabolaRegion ∪ {0}) := by
    exact Set.Subset.antisymm
      polar_subset_convexHull_dualParabolaRegion_union_zero
      convexHull_dualParabolaRegion_union_zero_subset_polar
  exact h

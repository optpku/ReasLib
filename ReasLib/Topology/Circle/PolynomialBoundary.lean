/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Circle.ClosedUnitDisk
public import ReasLib.Topology.Circle.Degree
public import ReasLib.Topology.Circle.Normalization
public import ReasLib.Topology.Circle.Rotation
import ReasLib.Topology.Homotopy.Algebra
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Homotopy.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Homotopy.Path
import Mathlib.Tactic.Ring

/-!
# Degree of normalized polynomial boundary maps

A complex polynomial `p` with no zeros on the unit circle defines a circle map
`z ↦ p(z) / ‖p(z)‖`. Its degree counts the roots of `p` in the open unit disk
with multiplicity.

For a polynomial without zeros on the closed disk, radial contraction gives a
homotopy to a constant map. For a monic polynomial whose roots all lie in the
open disk, a rescaled radial family gives a homotopy to the power map of exponent
`p.natDegree`. Factoring by the locations of the roots combines the two cases.

## References

* J. Peter May, *A Concise Course in Algebraic Topology*, Chapter 1, Section 7
  (normalized boundary maps and radial homotopies).
-/

public section

open Metric
open scoped ContinuousMap CircleDegree unitInterval BigOperators

namespace Polynomial

/-- A complex polynomial with no zeros on the closed unit disk is nonzero at the origin. -/
theorem eval_zero_ne_zero_of_no_root_closedUnitDisk (f : Polynomial ℂ)
    (hf : ∀ z : ℂ, z ∈ closedBall (0 : ℂ) 1 → f.eval z ≠ 0) : f.eval 0 ≠ 0 :=
  hf 0 (mem_closedBall_self zero_le_one)

/-- A complex polynomial with no zeros on the closed unit disk is nonzero on the unit circle. -/
theorem eval_ne_zero_on_circle_of_no_root_closedUnitDisk (f : Polynomial ℂ)
    (hf : ∀ z : ℂ, z ∈ closedBall (0 : ℂ) 1 → f.eval z ≠ 0) (z : Circle) :
    f.eval (z : ℂ) ≠ 0 :=
  hf z (Circle.mem_closedUnitDisk z)

/-- The normalized boundary function of a polynomial with no zeros on the unit circle is
continuous. -/
theorem continuous_normalizedBoundaryMap (f : Polynomial ℂ)
    (hf : ∀ z : Circle, f.eval (z : ℂ) ≠ 0) :
    Continuous fun z : Circle ↦ Circle.normalize (f.eval (z : ℂ)) (hf z) :=
  Circle.continuous_normalize_comp (f.continuous.comp continuous_subtype_val) hf

/-- The continuous map `z ↦ f(z) / ‖f(z)‖` on the unit circle for a polynomial with no zeros
there. -/
@[expose] noncomputable def normalizedBoundaryMap (f : Polynomial ℂ)
    (hf : ∀ z : Circle, f.eval (z : ℂ) ≠ 0) : C(Circle, Circle) where
  toFun z := Circle.normalize (f.eval (z : ℂ)) (hf z)
  continuous_toFun := f.continuous_normalizedBoundaryMap hf

/-- The normalized boundary map takes a unit circle point to the normalization of the
polynomial's value there. -/
@[simp] theorem normalizedBoundaryMap_apply (f : Polynomial ℂ)
    (hf : ∀ z : Circle, f.eval (z : ℂ) ≠ 0) (z : Circle) :
    f.normalizedBoundaryMap hf z = Circle.normalize (f.eval (z : ℂ)) (hf z) :=
  rfl

/-- The normalized boundary map of a product of two circle-nonvanishing polynomials is the
pointwise product of their normalized boundary maps. -/
theorem normalizedBoundaryMap_mul
    (f g : Polynomial ℂ)
    (hf : ∀ z : Circle, f.eval (z : ℂ) ≠ 0)
    (hg : ∀ z : Circle, g.eval (z : ℂ) ≠ 0) :
    normalizedBoundaryMap (f * g)
      (fun z ↦ by
        rw [Polynomial.eval_mul]
        exact mul_ne_zero (hf z) (hg z)) =
      normalizedBoundaryMap f hf * normalizedBoundaryMap g hg := by
  apply ContinuousMap.ext
  intro z
  simp only [normalizedBoundaryMap_apply, ContinuousMap.mul_apply]
  exact (Circle.normalize_congr (Polynomial.eval_mul ..) _ (mul_ne_zero (hf z) (hg z))).trans
    (Circle.normalize_mul _ _ (hf z) (hg z))

/-- Equal polynomials with no zeros on the unit circle have equal normalized boundary maps
for any proofs of boundary nonvanishing. -/
theorem normalizedBoundaryMap_congr {f g : Polynomial ℂ}
    (hfg : f = g)
    (hf : ∀ z : Circle, f.eval (z : ℂ) ≠ 0)
    (hg : ∀ z : Circle, g.eval (z : ℂ) ≠ 0) :
    normalizedBoundaryMap f hf = normalizedBoundaryMap g hg := by
  subst g
  rfl

/-- The normalized boundary map of a nonzero constant polynomial is the constant map at the
normalization of its value. -/
theorem normalizedBoundaryMap_C (a : ℂ) (ha : a ≠ 0) :
    normalizedBoundaryMap (Polynomial.C a)
      (fun z ↦ by simpa only [Polynomial.eval_C] using ha) =
      ContinuousMap.const Circle (Circle.normalize a ha) := by
  apply ContinuousMap.ext
  intro z
  simp only [normalizedBoundaryMap_apply, ContinuousMap.const_apply]
  exact Circle.normalize_congr (Polynomial.eval_C ..) _ ha

/-- If a polynomial has no zeros on the closed unit disk, its normalized boundary map is
homotopic to the constant at its normalized value at the origin. The radial family normalizes
`f(tz)` for `t ∈ [0, 1]`, using nonvanishing throughout the disk. -/
theorem normalizedBoundaryMap_homotopic_const_of_no_root_closedUnitDisk
    (f : Polynomial ℂ) (hf : ∀ z : ℂ, z ∈ closedBall (0 : ℂ) 1 → f.eval z ≠ 0) :
    (f.normalizedBoundaryMap (f.eval_ne_zero_on_circle_of_no_root_closedUnitDisk hf)).Homotopic
      (ContinuousMap.const Circle
        (Circle.normalize (f.eval 0) (f.eval_zero_ne_zero_of_no_root_closedUnitDisk hf))) := by
  let basepoint := Circle.normalize (f.eval 0) (f.eval_zero_ne_zero_of_no_root_closedUnitDisk hf)
  let g : I × Circle → ℂ := fun p ↦ f.eval (((p.1 : ℝ) : ℂ) * (p.2 : ℂ))
  have hnz (p : I × Circle) : g p ≠ 0 :=
    hf _ (Circle.unitInterval_mul_mem_closedUnitDisk p.1 p.2)
  have hg : Continuous g := by
    have ht : Continuous fun p : I × Circle ↦ ((p.1 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
    have hx : Continuous fun p : I × Circle ↦ (p.2 : ℂ) :=
      continuous_subtype_val.comp continuous_snd
    exact f.continuous.comp (ht.mul hx)
  have H : (ContinuousMap.const Circle basepoint).Homotopy
      (f.normalizedBoundaryMap (f.eval_ne_zero_on_circle_of_no_root_closedUnitDisk hf)) :=
    { toFun := fun p ↦ Circle.normalize (g p) (hnz p)
      continuous_toFun := Circle.continuous_normalize_comp hg hnz
      map_zero_left := fun x ↦
        Circle.normalize_congr (by simp [g]) (hnz (0, x))
          (f.eval_zero_ne_zero_of_no_root_closedUnitDisk hf)
      map_one_left := fun x ↦
        Circle.normalize_congr (by simp [g]) (hnz (1, x))
          (f.eval_ne_zero_on_circle_of_no_root_closedUnitDisk hf x) }
  exact ⟨H.symm⟩

/-- The normalized boundary map of a complex polynomial with no zeros on the closed unit disk
has degree zero, by homotopy invariance and the degree of a constant map. -/
theorem circleDegree_normalizedBoundaryMap_eq_zero_of_no_root_closedUnitDisk
    (f : Polynomial ℂ) (hf : ∀ z : ℂ, z ∈ closedBall (0 : ℂ) 1 → f.eval z ≠ 0) :
    deg(f.normalizedBoundaryMap (f.eval_ne_zero_on_circle_of_no_root_closedUnitDisk hf)) = 0 :=
  (circleDegree_eq_of_homotopic _ _
    (f.normalizedBoundaryMap_homotopic_const_of_no_root_closedUnitDisk hf)).trans
    (circleDegree_const _)

/-- A polynomial with no zeros for `‖z‖ ≥ 1` is nonzero on the unit circle. -/
theorem eval_ne_zero_on_circle_of_no_root_norm_ge_one
    (f : Polynomial ℂ) (hf : ∀ z : ℂ, 1 ≤ ‖z‖ → Polynomial.eval z f ≠ 0)
    (z : Circle) :
    Polynomial.eval (z : ℂ) f ≠ 0 := by
  -- Every point of `S¹` has norm `1`, so the outside-the-disk hypothesis applies on the boundary.
  exact hf z (by simp [Circle.norm_coe z])

/-- Multiplying a polynomial without unit-circle zeros by a nonzero constant rotates its
normalized boundary map by the normalized constant. -/
theorem normalizedBoundaryMap_mul_C_eq_mulRight
    (p : Polynomial ℂ) (hp : ∀ z : Circle, Polynomial.eval (z : ℂ) p ≠ 0)
    (a : ℂ) (ha : a ≠ 0) :
    Polynomial.normalizedBoundaryMap (p * Polynomial.C a)
      (fun z ↦ by
        rw [Polynomial.eval_mul, Polynomial.eval_C]
        exact mul_ne_zero (hp z) ha) =
      (ContinuousMap.mulRight (Circle.normalize a ha)).comp
        (Polynomial.normalizedBoundaryMap p hp) := by
  apply ContinuousMap.ext
  intro z
  simp only [Polynomial.normalizedBoundaryMap_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mulRight]
  exact (Circle.normalize_congr (by rw [Polynomial.eval_mul, Polynomial.eval_C]) _
    (mul_ne_zero (hp z) ha)).trans (Circle.normalize_mul _ a (hp z) ha)

/-- The coefficient-expanded radial family on the unit interval and circle, with leading term
`z ^ f.natDegree`. For a monic polynomial it extends the rescaled evaluation `t^n f(z / t)`
across time zero without a piecewise formula. -/
@[expose] noncomputable def monicRadialRawHomotopy (f : Polynomial ℂ) : I × Circle → ℂ := fun p ↦
  (∑ i ∈ Finset.range f.natDegree,
      f.coeff i * ((p.2 : ℂ) ^ i) * ((((p.1 : ℝ) : ℂ)) ^ (f.natDegree - i))) +
    ((p.2 : ℂ) ^ f.natDegree)

/-- The coefficient-expanded radial family is continuous on the unit interval times the unit circle. -/
theorem continuous_monicRadialRawHomotopy (f : Polynomial ℂ) :
    Continuous (Polynomial.monicRadialRawHomotopy f) := by
  have ht : Continuous fun p : I × Circle ↦ ((p.1 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
  have hz : Continuous fun p : I × Circle ↦ (p.2 : ℂ) :=
    continuous_subtype_val.comp continuous_snd
  exact (continuous_finsetSum _ fun i _ ↦
    (continuous_const.mul (hz.pow i)).mul (ht.pow (f.natDegree - i))).add
      (hz.pow f.natDegree)

/-- At nonzero time `t`, the radial family of a monic polynomial `f` equals `t^n f(z / t)`,
where `n = f.natDegree`. -/
theorem monicRadialRawHomotopy_eval_eq
    (f : Polynomial ℂ) (hmonic : f.Monic) (t : I) (z : Circle)
    (ht : (((t : ℝ) : ℂ)) ≠ 0) :
    Polynomial.monicRadialRawHomotopy f (t, z) =
      ((((t : ℝ) : ℂ)) ^ f.natDegree) * Polynomial.eval ((z : ℂ) / (((t : ℝ) : ℂ))) f := by
  let n := f.natDegree
  let tC : ℂ := ((t : ℝ) : ℂ)
  let zC : ℂ := (z : ℂ)
  change (∑ i ∈ Finset.range n, f.coeff i * zC ^ i * tC ^ (n - i)) + zC ^ n =
      tC ^ n * Polynomial.eval (zC / tC) f
  have hsum : f = Polynomial.X ^ n + ∑ i ∈ Finset.range n, Polynomial.C (f.coeff i) * Polynomial.X ^ i := by
    -- Monicity isolates the leading term and leaves only the lower-degree coefficients in the sum.
    simpa [n] using hmonic.as_sum
  have h_eval0 :
      Polynomial.eval (zC / tC) f =
        Polynomial.eval (zC / tC)
          (Polynomial.X ^ n + ∑ i ∈ Finset.range n, Polynomial.C (f.coeff i) * Polynomial.X ^ i) := by
    exact congrArg (Polynomial.eval (zC / tC)) hsum
  have h_eval :
      Polynomial.eval (zC / tC) f =
        (zC / tC) ^ n + ∑ i ∈ Finset.range n, f.coeff i * ((zC / tC) ^ i) := by
    -- Evaluate the monic decomposition term-by-term at `z / t`.
    calc
      Polynomial.eval (zC / tC) f =
          Polynomial.eval (zC / tC)
            (Polynomial.X ^ n + ∑ i ∈ Finset.range n, Polynomial.C (f.coeff i) * Polynomial.X ^ i) := h_eval0
      _ =
          Polynomial.eval (zC / tC) (Polynomial.X ^ n) +
            Polynomial.eval (zC / tC)
              (∑ i ∈ Finset.range n, Polynomial.C (f.coeff i) * Polynomial.X ^ i) := by
              rw [Polynomial.eval_add]
      _ =
          (zC / tC) ^ n +
            ∑ i ∈ Finset.range n,
              Polynomial.eval (zC / tC) (Polynomial.C (f.coeff i) * Polynomial.X ^ i) := by
              rw [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum]
      _ = (zC / tC) ^ n + ∑ i ∈ Finset.range n, f.coeff i * ((zC / tC) ^ i) := by
              simp
  have h_rhs :
      tC ^ n * Polynomial.eval (zC / tC) f =
        zC ^ n + ∑ i ∈ Finset.range n, f.coeff i * zC ^ i * tC ^ (n - i) := by
    -- Multiply the evaluated decomposition by `t^n`, then simplify each term separately.
    rw [h_eval, mul_add, Finset.mul_sum]
    congr 1
    · calc
        tC ^ n * ((zC / tC) ^ n) = tC ^ n * (zC ^ n / tC ^ n) := by
          rw [div_pow]
        _ = zC ^ n * (tC ^ n * (tC ^ n)⁻¹) := by
          rw [div_eq_mul_inv]
          ring
        _ = zC ^ n := by
          have hcancel : tC ^ n * (tC ^ n)⁻¹ = 1 := by
            exact mul_inv_cancel₀ (pow_ne_zero _ ht)
          rw [hcancel]
          simp
    · refine Finset.sum_congr rfl ?_
      intro i hi
      calc
        tC ^ n * (f.coeff i * ((zC / tC) ^ i)) = f.coeff i * (tC ^ n * ((zC / tC) ^ i)) := by
              ring
        _ = f.coeff i * (zC ^ i * tC ^ (n - i)) := by
          have hi_le : i ≤ n := Nat.le_of_lt (Finset.mem_range.mp hi)
          calc
            f.coeff i * (tC ^ n * ((zC / tC) ^ i)) =
                f.coeff i * (tC ^ n * (zC ^ i / tC ^ i)) := by
                  rw [div_pow]
            _ = f.coeff i * (zC ^ i * (tC ^ n * (tC ^ i)⁻¹)) := by
                  rw [div_eq_mul_inv]
                  ring
            _ = f.coeff i * (zC ^ i * tC ^ (n - i)) := by
                  rw [← pow_sub₀ tC ht hi_le]
        _ = f.coeff i * zC ^ i * tC ^ (n - i) := by
              ring
  rw [h_rhs, add_comm]

/-- At time zero every lower-degree summand vanishes, leaving the leading power `z ^ f.natDegree`. -/
theorem monicRadialRawHomotopy_zero (f : Polynomial ℂ) (z : Circle) :
    Polynomial.monicRadialRawHomotopy f (0, z) = (z : ℂ) ^ f.natDegree := by
  rw [Polynomial.monicRadialRawHomotopy]
  have hsum :
      ∑ i ∈ Finset.range f.natDegree,
        f.coeff i * (z : ℂ) ^ i * ((((0 : I) : ℝ) : ℂ) ^ (f.natDegree - i)) = 0 := by
    -- Each lower-order term contains a strictly positive power of `0`, so the whole sum vanishes.
    refine Finset.sum_eq_zero ?_
    intro i hi
    have hi_lt : i < f.natDegree := Finset.mem_range.mp hi
    have hsub : f.natDegree - i ≠ 0 := Nat.sub_ne_zero_of_lt hi_lt
    simp [hsub]
  rw [hsum]
  simp

/-- If a monic polynomial has no zeros for `‖z‖ ≥ 1`, its radial family is nowhere zero. -/
theorem monicRadialRawHomotopy_ne_zero
    (f : Polynomial ℂ) (hmonic : f.Monic)
    (hf : ∀ w : ℂ, 1 ≤ ‖w‖ → Polynomial.eval w f ≠ 0) (p : I × Circle) :
    Polynomial.monicRadialRawHomotopy f p ≠ 0 := by
  rcases p with ⟨t, z⟩
  by_cases ht : (((t : ℝ) : ℂ)) = 0
  · -- At `t = 0`, the leading monic term is the entire raw homotopy.
    have ht_zero : t = 0 := by
      apply Subtype.ext
      exact Complex.ofReal_eq_zero.mp ht
    have hraw : Polynomial.monicRadialRawHomotopy f (t, z) = (z : ℂ) ^ f.natDegree := by
      simpa [ht_zero] using Polynomial.monicRadialRawHomotopy_zero f z
    rw [hraw]
    exact pow_ne_zero f.natDegree z.coe_ne_zero
  · -- For `t ≠ 0`, return to the textbook formula and use the no-roots hypothesis.
    rw [Polynomial.monicRadialRawHomotopy_eval_eq f hmonic t z ht]
    refine mul_ne_zero (pow_ne_zero _ ht) ?_
    apply hf ((z : ℂ) / (((t : ℝ) : ℂ)))
    have htR : (t : ℝ) ≠ 0 := by
      intro ht_zero
      apply ht
      simp [ht_zero]
    have htI : t ≠ 0 := by
      intro ht_zero
      apply htR
      exact congrArg (fun s : I ↦ (s : ℝ)) ht_zero
    have ht_pos : 0 < (t : ℝ) := unitInterval.pos_iff_ne_zero.2 htI
    -- The boundary point has norm `1`, so dividing by `t ∈ (0, 1]` moves it to norm at least `1`.
    rw [norm_div, Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg t.2.1]
    simpa [one_div] using (one_le_inv₀ ht_pos).2 t.2.2

/-- The normalized boundary map of a monic polynomial with no zeros for `‖z‖ ≥ 1` is homotopic
to the power map with exponent `f.natDegree`, by normalizing the coefficient-expanded radial family. -/
theorem normalizedBoundaryMap_homotopic_zpow_of_monic
    (f : Polynomial ℂ) (hf : ∀ z : ℂ, 1 ≤ ‖z‖ → Polynomial.eval z f ≠ 0)
    (hmonic : f.Monic) :
    (Polynomial.normalizedBoundaryMap f
      (Polynomial.eval_ne_zero_on_circle_of_no_root_norm_ge_one f hf)).Homotopic
      ((ContinuousMap.id Circle) ^ (f.natDegree : ℤ)) := by
  have H :
      (((ContinuousMap.id Circle) ^ (f.natDegree : ℤ))).Homotopy
        (Polynomial.normalizedBoundaryMap f
          (Polynomial.eval_ne_zero_on_circle_of_no_root_norm_ge_one f hf)) :=
    { toFun := fun p ↦
        Circle.normalize
          (Polynomial.monicRadialRawHomotopy f p)
          (Polynomial.monicRadialRawHomotopy_ne_zero f hmonic hf p)
      continuous_toFun :=
        Circle.continuous_normalize_comp (Polynomial.continuous_monicRadialRawHomotopy f)
          (Polynomial.monicRadialRawHomotopy_ne_zero f hmonic hf)
      map_zero_left := by
        intro z
        -- At `t = 0`, only the leading monic term survives, giving the power map.
        calc
          Circle.normalize
              (Polynomial.monicRadialRawHomotopy f (0, z))
              (Polynomial.monicRadialRawHomotopy_ne_zero f hmonic hf (0, z)) =
            Circle.normalize ((z : ℂ) ^ f.natDegree) (pow_ne_zero f.natDegree z.coe_ne_zero) := by
              exact Circle.normalize_congr
                (Polynomial.monicRadialRawHomotopy_zero f z)
                (Polynomial.monicRadialRawHomotopy_ne_zero f hmonic hf (0, z))
                (pow_ne_zero f.natDegree z.coe_ne_zero)
          _ = (((ContinuousMap.id Circle) ^ (f.natDegree : ℤ)) z) := by
              simpa [ContinuousMap.zpow_apply, ContinuousMap.id_apply] using
                Circle.normalize_pow_coe z f.natDegree
      map_one_left := by
        intro z
        -- At `t = 1`, the normalized raw homotopy recovers the original boundary map.
        change
          Circle.normalize
              (Polynomial.monicRadialRawHomotopy f (1, z))
              (Polynomial.monicRadialRawHomotopy_ne_zero f hmonic hf (1, z)) =
            Circle.normalize (Polynomial.eval (z : ℂ) f)
              (Polynomial.eval_ne_zero_on_circle_of_no_root_norm_ge_one f hf z)
        have hraw :
            Polynomial.monicRadialRawHomotopy f (1, z) = Polynomial.eval (z : ℂ) f := by
          simpa using
            Polynomial.monicRadialRawHomotopy_eval_eq f hmonic 1 z (by simp : (((1 : I) : ℝ) : ℂ) ≠ 0)
        exact Circle.normalize_congr hraw
          (Polynomial.monicRadialRawHomotopy_ne_zero f hmonic hf (1, z))
          (Polynomial.eval_ne_zero_on_circle_of_no_root_norm_ge_one f hf z) }
  -- The explicit homotopy runs from the power map to the boundary map, so reverse it.
  exact ⟨H.symm⟩

/-- If a complex polynomial has no zeros for `‖z‖ ≥ 1`, the degree of its normalized boundary
map on the unit circle equals its natural degree. -/
theorem circleDegree_normalizedBoundaryMap_eq_natDegree
    (f : Polynomial ℂ) (hf : ∀ z : ℂ, 1 ≤ ‖z‖ → Polynomial.eval z f ≠ 0) :
    deg(Polynomial.normalizedBoundaryMap f
      (Polynomial.eval_ne_zero_on_circle_of_no_root_norm_ge_one f hf)) =
      (f.natDegree : ℤ) := by
  let hfCircle : ∀ z : Circle, Polynomial.eval (z : ℂ) f ≠ 0 :=
    Polynomial.eval_ne_zero_on_circle_of_no_root_norm_ge_one f hf
  have hf_eval_one : Polynomial.eval (1 : ℂ) f ≠ 0 := hf 1 (by simp)
  have hfnz : f ≠ 0 := by
    -- Evaluate at `1` to rule out the zero polynomial.
    intro hzero
    simp [hzero] at hf_eval_one
  have hlead : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hfnz
  let g : Polynomial ℂ := f * Polynomial.C f.leadingCoeff⁻¹
  have hgCircle : ∀ z : Circle, Polynomial.eval (z : ℂ) g ≠ 0 := by
    intro z
    -- Rescaling by a nonzero constant preserves boundary nonvanishing.
    dsimp [g]
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_ne_zero (hfCircle z) (inv_ne_zero hlead)
  have hgOutside : ∀ z : ℂ, 1 ≤ ‖z‖ → Polynomial.eval z g ≠ 0 := by
    intro z hz
    -- The same rescaling preserves nonvanishing on the whole exterior region.
    dsimp [g]
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_ne_zero (hf z hz) (inv_ne_zero hlead)
  have hmonic : g.Monic := by
    -- Normalize `f` by its leading coefficient to reach the monic case.
    dsimp [g]
    simpa using Polynomial.monic_mul_leadingCoeff_inv hfnz
  have hnatDegree : g.natDegree = f.natDegree := by
    -- Multiplying by the inverse leading coefficient does not change the degree.
    dsimp [g]
    simpa using Polynomial.natDegree_mul_leadingCoeff_inv f hfnz
  have hcompare :
      (Polynomial.normalizedBoundaryMap g hgCircle).Homotopic
        (Polynomial.normalizedBoundaryMap f hfCircle) := by
    -- The normalized boundary maps differ only by a constant phase rotation.
    rw [show g.normalizedBoundaryMap hgCircle = _ from
      Polynomial.normalizedBoundaryMap_mul_C_eq_mulRight f hfCircle _ (inv_ne_zero hlead)]
    simpa using
      ContinuousMap.Homotopic.comp
        (Circle.mulRight_homotopic_id
          (Circle.normalize f.leadingCoeff⁻¹ (inv_ne_zero hlead)))
        (ContinuousMap.Homotopic.refl (Polynomial.normalizedBoundaryMap f hfCircle))
  have hmonicHomotopy :
      (Polynomial.normalizedBoundaryMap g hgCircle).Homotopic
        ((ContinuousMap.id Circle) ^ (f.natDegree : ℤ)) := by
    -- Apply the monic case to the normalized polynomial `g`.
    simpa [hnatDegree] using
      Polynomial.normalizedBoundaryMap_homotopic_zpow_of_monic
        g hgOutside hmonic
  have hfinal :
      (Polynomial.normalizedBoundaryMap f hfCircle).Homotopic
        ((ContinuousMap.id Circle) ^ (f.natDegree : ℤ)) := by
    -- Undo the constant phase rotation, then use the monic homotopy.
    refine ContinuousMap.Homotopic.trans ?_ hmonicHomotopy
    exact ContinuousMap.Homotopic.symm hcompare
  calc
    deg(Polynomial.normalizedBoundaryMap f hfCircle) =
        deg((ContinuousMap.id Circle) ^ (f.natDegree : ℤ)) :=
      circleDegree_eq_of_homotopic _ _ hfinal
    _ = (f.natDegree : ℤ) := circleDegree_id_zpow _

/-- For a complex polynomial with no zeros on the unit circle, the degree of its normalized
boundary map `z ↦ p(z) / ‖p(z)‖` equals the number of roots in the open unit disk, counted with
multiplicity. -/
theorem circleDegree_normalizedBoundaryMap_eq_card_roots_norm_lt_one
    (p : Polynomial ℂ)
    (hp : ∀ z : Circle, p.eval (z : ℂ) ≠ 0) :
    deg(normalizedBoundaryMap p hp) =
      ((p.roots.filter fun z ↦ ‖z‖ < 1).card : ℤ) := by
  let sIn : Multiset ℂ := p.roots.filter fun z ↦ ‖z‖ < 1
  let sOut : Multiset ℂ := p.roots.filter fun z ↦ ¬ ‖z‖ < 1
  let pin : Polynomial ℂ := (sIn.map fun a ↦ Polynomial.X - Polynomial.C a).prod
  let pout : Polynomial ℂ := (sOut.map fun a ↦ Polynomial.X - Polynomial.C a).prod
  let q : Polynomial ℂ := pin * pout
  have hp_eval_one : Polynomial.eval (1 : ℂ) p ≠ 0 := by
    -- Evaluating on the circle at `1` rules out the zero polynomial.
    simpa using hp 1
  have hpnz : p ≠ 0 := by
    intro hpz
    simp [hpz] at hp_eval_one
  have hlead : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hpnz
  have hsplitRoots : sIn + sOut = p.roots := by
    -- The root multiset partitions into roots inside the open disk and its complement.
    simpa [sIn, sOut] using
      (Multiset.filter_add_not (p := fun z : ℂ ↦ ‖z‖ < 1) p.roots)
  have hroots : p.roots.card = p.natDegree := by
    -- Over `ℂ`, every polynomial splits, so the root multiset has full cardinality.
    simpa using (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
  have hpinMonic : pin.Monic := by
    -- Each factor `X - a` is monic, so their multiset product is monic.
    dsimp [pin]
    exact Polynomial.monic_multiset_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_sub_C a
  have hpoutMonic : pout.Monic := by
    -- The complementary root factor is also monic for the same reason.
    dsimp [pout]
    exact Polynomial.monic_multiset_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_sub_C a
  have hpinnz : pin ≠ 0 := hpinMonic.ne_zero
  have hpoutnz : pout ≠ 0 := hpoutMonic.ne_zero
  have hpinRoots : pin.roots = sIn := Polynomial.roots_multiset_prod_X_sub_C sIn
  have hpoutRoots : pout.roots = sOut := Polynomial.roots_multiset_prod_X_sub_C sOut
  have hpinDegree : pin.natDegree = sIn.card := by
    rw [(IsAlgClosed.splits pin).natDegree_eq_card_roots, hpinRoots]
  have hpinOutside : ∀ z : ℂ, 1 ≤ ‖z‖ → Polynomial.eval z pin ≠ 0 := by
    intro z hzNorm hzEval
    have hz_mem_pin := (Polynomial.mem_roots hpinnz).2 hzEval
    rw [hpinRoots] at hz_mem_pin
    change z ∈ p.roots.filter (fun w : ℂ ↦ ‖w‖ < 1) at hz_mem_pin
    exact (not_lt_of_ge hzNorm) (Multiset.mem_filter.mp hz_mem_pin).2
  have hpoutClosed : ∀ z : ℂ, z ∈ Metric.closedBall (0 : ℂ) 1 → Polynomial.eval z pout ≠ 0 := by
    intro z hzBall hzEval
    have hz_mem_pout := (Polynomial.mem_roots hpoutnz).2 hzEval
    rw [hpoutRoots] at hz_mem_pout
    change z ∈ p.roots.filter (fun w : ℂ ↦ ¬ ‖w‖ < 1) at hz_mem_pout
    obtain ⟨hz_mem_p, hz_not_lt⟩ := Multiset.mem_filter.mp hz_mem_pout
    have hz_le : ‖z‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hzBall
    have hz_norm : ‖z‖ = 1 := le_antisymm hz_le (not_lt.mp hz_not_lt)
    let w : Circle := ⟨z, mem_sphere_zero_iff_norm.2 hz_norm⟩
    exact hp w ((Polynomial.mem_roots hpnz).1 hz_mem_p)
  have hpinCircle : ∀ z : Circle, Polynomial.eval (z : ℂ) pin ≠ 0 :=
    Polynomial.eval_ne_zero_on_circle_of_no_root_norm_ge_one pin hpinOutside
  have hpoutCircle : ∀ z : Circle, Polynomial.eval (z : ℂ) pout ≠ 0 :=
    Polynomial.eval_ne_zero_on_circle_of_no_root_closedUnitDisk pout hpoutClosed
  have hfactor : Polynomial.C p.leadingCoeff * q = p := by
    -- Rewrite `p` as its leading coefficient times the product over the inside/outside root split.
    have hrootProd :
        (p.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod = q := by
      calc
        (p.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod =
            (((sIn + sOut).map fun a ↦ Polynomial.X - Polynomial.C a).prod) := by
              rw [← hsplitRoots]
        _ = (sIn.map fun a ↦ Polynomial.X - Polynomial.C a).prod *
              (sOut.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
              rw [Multiset.map_add, Multiset.prod_add]
        _ = q := by
              rfl
    calc
      Polynomial.C p.leadingCoeff * q =
          Polynomial.C p.leadingCoeff * (p.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
            rw [hrootProd]
      _ = p := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := p) hroots
  have hqCircle : ∀ z : Circle, Polynomial.eval (z : ℂ) q ≠ 0 := by
    intro z
    -- The product factor is nonzero on `S¹` because both subfactors are.
    dsimp [q]
    rw [Polynomial.eval_mul]
    exact mul_ne_zero (hpinCircle z) (hpoutCircle z)
  have hq_mul_C : q * Polynomial.C p.leadingCoeff = p := by
    -- Move the constant leading-coefficient factor to the right for the boundary-map lemma.
    calc
      q * Polynomial.C p.leadingCoeff = Polynomial.C p.leadingCoeff * q := by
        rw [mul_comm]
      _ = p := hfactor
  have hconstCompare :
      (normalizedBoundaryMap p hp).Homotopic
        (normalizedBoundaryMap q hqCircle) := by
    have hqCircleMul : ∀ z : Circle, Polynomial.eval (z : ℂ) (q * Polynomial.C p.leadingCoeff) ≠ 0 := by
      intro z
      rw [Polynomial.eval_mul, Polynomial.eval_C]
      exact mul_ne_zero (hqCircle z) hlead
    have hp_eq :
        normalizedBoundaryMap p hp =
          normalizedBoundaryMap (q * Polynomial.C p.leadingCoeff) hqCircleMul := by
      symm
      exact normalizedBoundaryMap_congr hq_mul_C hqCircleMul hp
    have hleadConst :
        (ContinuousMap.const Circle (Circle.normalize p.leadingCoeff hlead)).Homotopic
          (1 : C(Circle, Circle)) := by
      -- The leading coefficient contributes only a constant phase on the boundary.
      rw [show (1 : C(Circle, Circle)) = ContinuousMap.const Circle (1 : Circle) by rfl]
      simpa using
        (ContinuousMap.homotopic_const_iff).2
          (PathConnectedSpace.joined (Circle.normalize p.leadingCoeff hlead) 1)
    -- Split off the leading coefficient and remove its constant phase by homotopy.
    rw [hp_eq]
    rw [normalizedBoundaryMap_mul q (Polynomial.C p.leadingCoeff) hqCircle
      (fun z ↦ by simpa [Polynomial.eval_C] using hlead)]
    rw [normalizedBoundaryMap_C]
    simpa using
      ContinuousMap.Homotopic.mul
        (ContinuousMap.Homotopic.refl (normalizedBoundaryMap q hqCircle))
        hleadConst
  have hpinHom :
      (normalizedBoundaryMap pin hpinCircle).Homotopic
        ((ContinuousMap.id Circle) ^ (sIn.card : ℤ)) := by
    -- The inside-root factor contributes one degree for each root inside the open disk.
    simpa only [hpinDegree] using
      Polynomial.normalizedBoundaryMap_homotopic_zpow_of_monic
        pin hpinOutside hpinMonic
  let cOut : Circle :=
    Circle.normalize (Polynomial.eval (0 : ℂ) pout)
      (Polynomial.eval_zero_ne_zero_of_no_root_closedUnitDisk pout hpoutClosed)
  have hpoutHom :
      (normalizedBoundaryMap pout hpoutCircle).Homotopic
        (ContinuousMap.const Circle cOut) := by
    -- The complementary factor has no zeros on the closed disk, so its boundary map contracts to
    -- a constant.
    exact
      Polynomial.normalizedBoundaryMap_homotopic_const_of_no_root_closedUnitDisk pout hpoutClosed
  have hconstOut :
      (ContinuousMap.const Circle cOut).Homotopic (1 : C(Circle, Circle)) := by
    -- Any constant map on `S¹` is homotopic to the constant map at `1`.
    rw [show (1 : C(Circle, Circle)) = ContinuousMap.const Circle (1 : Circle) by rfl]
    simpa using (ContinuousMap.homotopic_const_iff).2 (PathConnectedSpace.joined cOut 1)
  have hqHom :
      (normalizedBoundaryMap q hqCircle).Homotopic
        ((ContinuousMap.id Circle) ^ (sIn.card : ℤ)) := by
    have hmul :
        (normalizedBoundaryMap q hqCircle).Homotopic
          (((ContinuousMap.id Circle) ^ (sIn.card : ℤ)) * ContinuousMap.const Circle cOut) := by
      -- Factor the boundary map of `q = pin * pout` and combine the two imported homotopies.
      dsimp [q]
      rw [normalizedBoundaryMap_mul pin pout hpinCircle hpoutCircle]
      exact ContinuousMap.Homotopic.mul hpinHom hpoutHom
    refine ContinuousMap.Homotopic.trans hmul ?_
    -- Finally remove the constant factor on the right.
    simpa [mul_one] using
      ContinuousMap.Homotopic.mul
        (ContinuousMap.Homotopic.refl ((ContinuousMap.id Circle) ^ (sIn.card : ℤ)))
        hconstOut
  have hfinal :
      (normalizedBoundaryMap p hp).Homotopic
        ((ContinuousMap.id Circle) ^ (sIn.card : ℤ)) := by
    -- Concatenate the leading-coefficient reduction with the inside/outside factor homotopy.
    exact ContinuousMap.Homotopic.trans hconstCompare hqHom
  calc
    deg(normalizedBoundaryMap p hp) =
        deg((ContinuousMap.id Circle) ^ (sIn.card : ℤ)) :=
      circleDegree_eq_of_homotopic _ _ hfinal
    _ = (sIn.card : ℤ) := circleDegree_id_zpow _
    _ = ((p.roots.filter fun z ↦ ‖z‖ < 1).card : ℤ) := rfl

end Polynomial

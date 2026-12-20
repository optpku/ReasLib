/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Optimization.Proximal.Basic
public import ReasLib.Analysis.Convex.ProperFunction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ext

/-!
# Proximal mappings of functions of a coordinate sum

For a proper extended-real-valued function `g` on a real inner product space,
this module computes the proximal mapping of `y ↦ g (∑ i, y i)` on a finite
ℓ² product. With `n` coordinates, it takes each proximal minimizer `z` of
`n g` at `∑ i, x i` and adds the same correction `(z - ∑ i, x i) / n`
to every coordinate of `x`. This is the point nearest to `x` among vectors
with sum `z`. The empty product has a unique point and is covered by the
set-valued formula.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 6.
-/

@[expose] public section

open scoped BigOperators
open WithLp (toLp)

noncomputable section

universe u

variable {ι : Type u} [Fintype ι]
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For positive finite cardinality, the proximal objective of the cardinality-scaled function on the coordinate sum equals the pullback objective on the average-shift section multiplied by the cardinality. -/
lemma scaled_objective_on_average_shift
    (g : E → EReal) (hcard : 0 < Fintype.card ι) (x : PiLp (2 : ENNReal) (fun _ : ι ↦ E)) (z : E) :
    proximal_objective (((Fintype.card ι : ℝ) : EReal) • g) (∑ i, x i) z =
      (((Fintype.card ι : ℝ) : EReal) *
        proximal_objective (fun y : PiLp (2 : ENNReal) (fun _ : ι ↦ E) ↦ g (∑ i, y i)) x
          (x + toLp 2 (fun _ : ι ↦ (1 / (Fintype.card ι : ℝ)) • (z - ∑ i, x i)))) := by
  let s : EReal := ((Fintype.card ι : ℝ) : EReal)
  have hs_nonneg_real : 0 ≤ (Fintype.card ι : ℝ) := by
    positivity
  have hs_nonneg : 0 ≤ s := by
    change (0 : EReal) ≤ ((Fintype.card ι : ℝ) : EReal)
    exact_mod_cast hs_nonneg_real
  have hs_top : s ≠ ⊤ := EReal.coe_ne_top _
  have hinv_nonneg : 0 ≤ (1 / (Fintype.card ι : ℝ)) := by
    positivity
  have hquad_real :
      ((1 / 2 : ℝ) * ‖z - ∑ i, x i‖ ^ (2 : ℕ)) =
        (Fintype.card ι : ℝ) *
          ((1 / 2 : ℝ) *
            ‖(toLp 2 (fun _ : ι ↦ (1 / (Fintype.card ι : ℝ)) • (z - ∑ i, x i)) : PiLp (2 : ENNReal) (fun _ : ι ↦ E))‖ ^
              (2 : ℕ)) := by
    -- The constant-tuple norm formula supplies the exact cardinality scaling.
    rw [constant_tuple_norm_sq]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hinv_nonneg]
    field_simp [hcard.ne']
  have hquad :
      ((((1 / 2 : ℝ) * ‖z - ∑ i, x i‖ ^ (2 : ℕ)) : ℝ) : EReal) =
        (((Fintype.card ι : ℝ) : EReal) *
          (((((1 / 2 : ℝ) *
            ‖(toLp 2 (fun _ : ι ↦ (1 / (Fintype.card ι : ℝ)) • (z - ∑ i, x i)) : PiLp (2 : ENNReal) (fun _ : ι ↦ E))‖ ^
              (2 : ℕ)) : ℝ)) : EReal)) := by
    exact_mod_cast hquad_real
  have hsection :
      g z +
          (((((1 / 2 : ℝ) *
            ‖(toLp 2 (fun _ : ι ↦ (1 / (Fintype.card ι : ℝ)) • (z - ∑ i, x i)) : PiLp (2 : ENNReal) (fun _ : ι ↦ E))‖ ^
              (2 : ℕ)) : ℝ)) : EReal) =
        proximal_objective (fun y : PiLp (2 : ENNReal) (fun _ : ι ↦ E) ↦ g (∑ i, y i)) x
          (x + toLp 2 (fun _ : ι ↦ (1 / (Fintype.card ι : ℝ)) • (z - ∑ i, x i))) := by
    -- Evaluating the pullback objective on the section replaces the sum by `z`.
    rw [proximal_objective_apply, sum_average_shift_eq hcard x z]
    simp
  calc
    proximal_objective (((Fintype.card ι : ℝ) : EReal) • g) (∑ i, x i) z
        = s * g z + ((((1 / 2 : ℝ) * ‖z - ∑ i, x i‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
            simp [proximal_objective, s]
    _ = s * g z +
          (s * (((((1 / 2 : ℝ) *
            ‖(toLp 2 (fun _ : ι ↦ (1 / (Fintype.card ι : ℝ)) • (z - ∑ i, x i)) : PiLp (2 : ENNReal) (fun _ : ι ↦ E))‖ ^
              (2 : ℕ)) : ℝ)) : EReal)) := by
            rw [hquad]
    _ = s *
          (g z +
            (((((1 / 2 : ℝ) *
              ‖(toLp 2 (fun _ : ι ↦ (1 / (Fintype.card ι : ℝ)) • (z - ∑ i, x i)) : PiLp (2 : ENNReal) (fun _ : ι ↦ E))‖ ^
                (2 : ℕ)) : ℝ)) : EReal)) := by
            rw [EReal.left_distrib_of_nonneg_of_ne_top hs_nonneg hs_top]
    _ = s * proximal_objective (fun y : PiLp (2 : ENNReal) (fun _ : ι ↦ E) ↦ g (∑ i, y i)) x
          (x + toLp 2 (fun _ : ι ↦ (1 / (Fintype.card ι : ℝ)) • (z - ∑ i, x i))) := by
            simpa [s] using congrArg (fun t : EReal ↦ s * t) hsection

/-- For positive finite cardinality, the cardinality-scaled proximal objective at the coordinate sum is bounded above by the cardinality times the pullback proximal objective. -/
lemma scaled_objective_le_along_sum_fiber
    (g : E → EReal) (hcard : 0 < Fintype.card ι) (x u : PiLp (2 : ENNReal) (fun _ : ι ↦ E)) :
    proximal_objective (((Fintype.card ι : ℝ) : EReal) • g) (∑ i, x i) (∑ i, u i) ≤
      (((Fintype.card ι : ℝ) : EReal) *
        proximal_objective (fun y : PiLp (2 : ENNReal) (fun _ : ι ↦ E) ↦ g (∑ i, y i)) x u) := by
  let s : EReal := ((Fintype.card ι : ℝ) : EReal)
  let δ : E := (1 / (Fintype.card ι : ℝ)) • ((∑ i, u i) - (∑ i, x i))
  have hs_nonneg_real : 0 ≤ (Fintype.card ι : ℝ) := by
    positivity
  have hs_nonneg : 0 ≤ s := by
    change (0 : EReal) ≤ ((Fintype.card ι : ℝ) : EReal)
    exact_mod_cast hs_nonneg_real
  have hs_top : s ≠ ⊤ := EReal.coe_ne_top _
  have hinv_nonneg : 0 ≤ (1 / (Fintype.card ι : ℝ)) := by
    positivity
  have hsplit := average_shift_norm_sq_split (ι := ι) (E := E) hcard x u
  have hconst : ‖(toLp 2 (fun _ : ι ↦ δ) : PiLp (2 : ENNReal) (fun _ : ι ↦ E))‖ ^ (2 : ℕ) =
      (1 / (Fintype.card ι : ℝ)) * ‖(∑ i, u i) - (∑ i, x i)‖ ^ (2 : ℕ) := by
    -- Rewrite the constant-tuple norm in the averaged coordinates.
    rw [constant_tuple_norm_sq]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hinv_nonneg]
    field_simp [hcard.ne']
  have hres_nonneg : 0 ≤ ‖u - x - toLp 2 (fun _ : ι ↦ δ)‖ ^ (2 : ℕ) := by
    positivity
  have hbase :
      (1 / (Fintype.card ι : ℝ)) * ‖(∑ i, u i) - (∑ i, x i)‖ ^ (2 : ℕ) ≤ ‖u - x‖ ^ (2 : ℕ) := by
    -- The residual square is nonnegative, so dropping it only lowers the norm split.
    rw [hsplit, hconst]
    nlinarith
  have hsq_le : ‖(∑ i, u i) - (∑ i, x i)‖ ^ (2 : ℕ) ≤ (Fintype.card ι : ℝ) * ‖u - x‖ ^ (2 : ℕ) := by
    have hcardR_pos : 0 < (Fintype.card ι : ℝ) := by
      positivity
    calc
      ‖(∑ i, u i) - (∑ i, x i)‖ ^ (2 : ℕ)
          = (Fintype.card ι : ℝ) *
              ((1 / (Fintype.card ι : ℝ)) * ‖(∑ i, u i) - (∑ i, x i)‖ ^ (2 : ℕ)) := by
                field_simp [hcard.ne']
      _ ≤ (Fintype.card ι : ℝ) * ‖u - x‖ ^ (2 : ℕ) :=
            mul_le_mul_of_nonneg_left hbase hcardR_pos.le
  have hhalf :
      ((1 / 2 : ℝ) * ‖(∑ i, u i) - (∑ i, x i)‖ ^ (2 : ℕ)) ≤
        (Fintype.card ι : ℝ) * ((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) := by
    -- Multiply the squared-norm comparison by the common nonnegative factor `1 / 2`.
    have hhalf_base := mul_le_mul_of_nonneg_left hsq_le (show 0 ≤ (1 / 2 : ℝ) by positivity)
    simpa [mul_assoc, mul_left_comm, mul_comm] using hhalf_base
  have hquad :
      ((((1 / 2 : ℝ) * ‖(∑ i, u i) - (∑ i, x i)‖ ^ (2 : ℕ)) : ℝ) : EReal) ≤
        (((Fintype.card ι : ℝ) : EReal) *
          (((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) : ℝ)) : EReal)) := by
    exact_mod_cast hhalf
  -- Compare the codomain quadratic term against the product-space quadratic term.
  calc
    proximal_objective (((Fintype.card ι : ℝ) : EReal) • g) (∑ i, x i) (∑ i, u i)
        = s * g (∑ i, u i) +
            ((((1 / 2 : ℝ) * ‖(∑ i, u i) - (∑ i, x i)‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
            simp [proximal_objective, s]
    _ ≤ s * g (∑ i, u i) +
          (s * (((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) : ℝ)) : EReal)) := by
            simpa [add_assoc, add_left_comm, add_comm] using!
              add_le_add_left hquad (s * g (∑ i, u i))
    _ = s * (g (∑ i, u i) + (((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) : ℝ)) : EReal)) := by
            rw [EReal.left_distrib_of_nonneg_of_ne_top hs_nonneg hs_top]
    _ = s * proximal_objective (fun y : PiLp (2 : ENNReal) (fun _ : ι ↦ E) ↦ g (∑ i, y i)) x u := by
            simp [proximal_objective, s]

/-- A proximal minimizer of a function pulled back along coordinate summation maps to a proximal minimizer of the cardinality-scaled function when the index type has positive cardinality. -/
private lemma pullback_minimizer_maps_to_scaled_minimizer
    (g : E → EReal) (hcard : 0 < Fintype.card ι) (x u : PiLp (2 : ENNReal) (fun _ : ι ↦ E))
    (hu : u ∈ prox[fun y : PiLp (2 : ENNReal) (fun _ : ι ↦ E) ↦ g (∑ i, y i)] x) :
    (∑ i, u i) ∈ prox[((Fintype.card ι : ℝ) : EReal) • g] (∑ i, x i) := by
  let T : E → PiLp (2 : ENNReal) (fun _ : ι ↦ E) := fun z ↦
    x + toLp 2 (fun _ : ι ↦ (1 / (Fintype.card ι : ℝ)) • (z - ∑ i, x i))
  have hs_nonneg_real : 0 ≤ (Fintype.card ι : ℝ) := by
    positivity
  have hs_nonneg : 0 ≤ (((Fintype.card ι : ℝ) : EReal)) := by
    exact_mod_cast hs_nonneg_real
  rw [mem_proximal_mapping_iff] at hu ⊢
  rw [isMinOn_univ_iff] at hu ⊢
  intro z
  have huz :
      proximal_objective (fun y : PiLp (2 : ENNReal) (fun _ : ι ↦ E) ↦ g (∑ i, y i)) x u ≤
        proximal_objective (fun y : PiLp (2 : ENNReal) (fun _ : ι ↦ E) ↦ g (∑ i, y i)) x (T z) := hu (T z)
  have hscaled :
      (((Fintype.card ι : ℝ) : EReal) * proximal_objective (fun y : PiLp (2 : ENNReal) (fun _ : ι ↦ E) ↦ g (∑ i, y i)) x u) ≤
        (((Fintype.card ι : ℝ) : EReal) *
          proximal_objective (fun y : PiLp (2 : ENNReal) (fun _ : ι ↦ E) ↦ g (∑ i, y i)) x (T z)) :=
    mul_le_mul_of_nonneg_left huz hs_nonneg
  -- Compare the pullback minimizer against the canonical section over `z`.
  calc
    proximal_objective (((Fintype.card ι : ℝ) : EReal) • g) (∑ i, x i) (∑ i, u i)
        ≤ (((Fintype.card ι : ℝ) : EReal) *
            proximal_objective (fun y : PiLp (2 : ENNReal) (fun _ : ι ↦ E) ↦ g (∑ i, y i)) x u) :=
          scaled_objective_le_along_sum_fiber g hcard x u
    _ ≤ (((Fintype.card ι : ℝ) : EReal) *
          proximal_objective (fun y : PiLp (2 : ENNReal) (fun _ : ι ↦ E) ↦ g (∑ i, y i)) x (T z)) := hscaled
    _ = proximal_objective (((Fintype.card ι : ℝ) : EReal) • g) (∑ i, x i) z := by
          simpa [T] using (scaled_objective_on_average_shift g hcard x z).symm

/-- For a proper extended-real-valued function and positive finite cardinality, every proximal minimizer of its pullback along coordinate summation equals the average-shift section above its summed image. -/
lemma pullback_minimizer_eq_average_shift
    (g : E → EReal) (hg_proper : IsProperExtendedRealFunction g)
    (hcard : 0 < Fintype.card ι) (x u : PiLp (2 : ENNReal) (fun _ : ι ↦ E))
    (hu : u ∈ prox[fun y : PiLp (2 : ENNReal) (fun _ : ι ↦ E) ↦ g (∑ i, y i)] x) :
    u = x + toLp 2 (fun _ : ι ↦ (1 / (Fintype.card ι : ℝ)) • ((∑ i, u i) - (∑ i, x i))) := by
  let T : E → PiLp (2 : ENNReal) (fun _ : ι ↦ E) := fun z ↦
    x + toLp 2 (fun _ : ι ↦ (1 / (Fintype.card ι : ℝ)) • (z - ∑ i, x i))
  rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hu
  rcases hg_proper.effective_domain_nonempty with ⟨z₀, hz₀_eff⟩
  have hz₀_top : g z₀ ≠ ⊤ := (mem_effective_domain.mp hz₀_eff).ne
  have hobj_Tz₀_top : proximal_objective (fun y : PiLp (2 : ENNReal) (fun _ : ι ↦ E) ↦ g (∑ i, y i)) x (T z₀) ≠ ⊤ := by
    -- Properness gives a finite competitor on the canonical section.
    intro htop
    have hfinite :
        g z₀ + ((((1 / 2 : ℝ) * ‖T z₀ - x‖ ^ (2 : ℕ)) : ℝ) : EReal) ≠ ⊤ :=
      EReal.add_ne_top hz₀_top (EReal.coe_ne_top _)
    have htop' := htop
    rw [proximal_objective_apply, sum_average_shift_eq hcard x z₀] at htop'
    exact hfinite htop'
  have hgu_top : g (∑ i, u i) ≠ ⊤ := by
    -- A minimizer cannot lie above a finite competitor.
    intro hgu_top
    have hcompare₀ :
        proximal_objective (fun y : PiLp (2 : ENNReal) (fun _ : ι ↦ E) ↦ g (∑ i, y i)) x u ≤
          proximal_objective (fun y : PiLp (2 : ENNReal) (fun _ : ι ↦ E) ↦ g (∑ i, y i)) x (T z₀) := hu (T z₀)
    have htop_eq : proximal_objective (fun y : PiLp (2 : ENNReal) (fun _ : ι ↦ E) ↦ g (∑ i, y i)) x u = ⊤ := by
      calc
        proximal_objective (fun y : PiLp (2 : ENNReal) (fun _ : ι ↦ E) ↦ g (∑ i, y i)) x u
            = g (∑ i, u i) + ((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
                simp [proximal_objective_apply]
        _ = ⊤ := by
              rw [hgu_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    have htop_le : (⊤ : EReal) ≤ proximal_objective (fun y : PiLp (2 : ENNReal) (fun _ : ι ↦ E) ↦ g (∑ i, y i)) x (T z₀) := by
      calc
        (⊤ : EReal) = proximal_objective (fun y : PiLp (2 : ENNReal) (fun _ : ι ↦ E) ↦ g (∑ i, y i)) x u := htop_eq.symm
        _ ≤ proximal_objective (fun y : PiLp (2 : ENNReal) (fun _ : ι ↦ E) ↦ g (∑ i, y i)) x (T z₀) := hcompare₀
    exact hobj_Tz₀_top (top_le_iff.mp htop_le)
  let Tu : PiLp (2 : ENNReal) (fun _ : ι ↦ E) := T (∑ i, u i)
  have hsumTu : (∑ i, Tu i) = ∑ i, u i := by
    simpa [Tu, T] using sum_average_shift_eq hcard x (∑ i, u i)
  have hcompare :
      proximal_objective (fun y : PiLp (2 : ENNReal) (fun _ : ι ↦ E) ↦ g (∑ i, y i)) x u ≤
        proximal_objective (fun y : PiLp (2 : ENNReal) (fun _ : ι ↦ E) ↦ g (∑ i, y i)) x Tu := hu Tu
  have hcompare_real :
      (g (∑ i, u i)).toReal + (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) ≤
        (g (∑ i, u i)).toReal + (1 / 2 : ℝ) * ‖Tu - x‖ ^ (2 : ℕ) := by
    -- After ruling out `⊤`, both proximal values can be compared in `ℝ`.
    have hg_sum_ne_bot : g (∑ i, u i) ≠ ⊥ := hg_proper.ne_bot _
    exact EReal.coe_le_coe_iff.mp <| by
      simpa [proximal_objective_apply, hsumTu, EReal.coe_add,
        EReal.coe_toReal hgu_top hg_sum_ne_bot] using hcompare
  have hsq_le : ‖u - x‖ ^ (2 : ℕ) ≤ ‖Tu - x‖ ^ (2 : ℕ) := by
    nlinarith
  have hTu_sub :
      Tu - x =
        toLp 2 (fun _ : ι ↦ (1 / (Fintype.card ι : ℝ)) • ((∑ i, u i) - (∑ i, x i))) := by
    simp [Tu, T]
  have huTu_sub : u - x - (Tu - x) = u - Tu := by
    -- The residual from the norm split is exactly the difference `u - Tu`.
    ext i
    simp [Tu, T, sub_eq_add_neg, add_assoc, add_comm]
  have hsplit : ‖u - x‖ ^ (2 : ℕ) = ‖Tu - x‖ ^ (2 : ℕ) + ‖u - Tu‖ ^ (2 : ℕ) := by
    -- Rewrite the abstract fiber split using the concrete section point `Tu`.
    calc
      ‖u - x‖ ^ (2 : ℕ)
          = ‖toLp 2 (fun _ : ι ↦ (1 / (Fintype.card ι : ℝ)) • ((∑ i, u i) - (∑ i, x i)))‖ ^
              (2 : ℕ) +
            ‖u - x -
                toLp 2 (fun _ : ι ↦ (1 / (Fintype.card ι : ℝ)) • ((∑ i, u i) - (∑ i, x i)))‖ ^
              (2 : ℕ) :=
            average_shift_norm_sq_split (ι := ι) (E := E) hcard x u
      _ = ‖Tu - x‖ ^ (2 : ℕ) + ‖u - Tu‖ ^ (2 : ℕ) := by
            rw [← hTu_sub, huTu_sub]
  have hres_zero : ‖u - Tu‖ ^ (2 : ℕ) = 0 := by
    nlinarith [hsplit, hsq_le]
  have hnorm_zero : ‖u - Tu‖ = 0 := eq_zero_of_pow_eq_zero hres_zero
  have hu_eq_Tu : u = Tu := sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
  simpa [Tu, T] using hu_eq_Tu

/-- For a proper extended-real-valued function `g` on a real inner-product space, the proximal
set of `y ↦ g (∑ i, y i)` on the finite `L²` product is the image of the proximal set of
`(Fintype.card ι) g` at `∑ i, x i` under the constant average correction
`z ↦ x + toLp 2 (fun _ ↦ (1 / Fintype.card ι) • (z - ∑ i, x i))`.
The empty family is included: both sides are the unique point of the empty product.
Properness supplies the no-bottom condition and a finite-value witness, excluding the
degenerate constant-`⊤` objective. Completeness, closedness and convexity are not required. -/
theorem proximal_mapping_sum_precompose_eq_image
    (g : E → EReal) (hg_proper : IsProperExtendedRealFunction g) (x : PiLp (2 : ENNReal) (fun _ : ι ↦ E)) :
    prox[fun y : PiLp (2 : ENNReal) (fun _ : ι ↦ E) ↦ g (∑ i, y i)] x =
      (fun z : E ↦
        x + toLp 2 (fun _ : ι ↦ (1 / (Fintype.card ι : ℝ)) • (z - ∑ i, x i))) ''
        prox[((Fintype.card ι : ℝ) : EReal) • g] (∑ i, x i) := by
  by_cases hι : Nonempty ι
  · let T : E → PiLp (2 : ENNReal) (fun _ : ι ↦ E) := fun z ↦
      x + toLp 2 (fun _ : ι ↦ (1 / (Fintype.card ι : ℝ)) • (z - ∑ i, x i))
    have hcard : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr hι
    have hs_nonneg_real : 0 ≤ (Fintype.card ι : ℝ) := by
      positivity
    have hs_nonneg : 0 ≤ (((Fintype.card ι : ℝ) : EReal)) := by
      exact_mod_cast hs_nonneg_real
    have hs_top : (((Fintype.card ι : ℝ) : EReal)) ≠ ⊤ := EReal.coe_ne_top _
    have hs_bot : (((Fintype.card ι : ℝ) : EReal)) ≠ ⊥ := EReal.coe_ne_bot _
    have hs_zero : (((Fintype.card ι : ℝ) : EReal)) ≠ 0 := by
      exact_mod_cast hcard.ne'
    ext u
    constructor
    · intro hu
      rw [Set.mem_image]
      refine ⟨∑ i, u i, pullback_minimizer_maps_to_scaled_minimizer g hcard x u hu, ?_⟩
      -- A pullback minimizer must lie on the canonical average-shift section.
      simpa [T] using (pullback_minimizer_eq_average_shift g hg_proper hcard x u hu).symm
    · rintro ⟨z, hz, rfl⟩
      rw [mem_proximal_mapping_iff] at hz ⊢
      rw [isMinOn_univ_iff] at hz ⊢
      intro v
      have hscaled :
          (((Fintype.card ι : ℝ) : EReal) *
            proximal_objective (fun y : PiLp (2 : ENNReal) (fun _ : ι ↦ E) ↦ g (∑ i, y i)) x (T z)) ≤
            (((Fintype.card ι : ℝ) : EReal) *
              proximal_objective (fun y : PiLp (2 : ENNReal) (fun _ : ι ↦ E) ↦ g (∑ i, y i)) x v) := by
        -- Route correction: scale once in `EReal`, compare on the codomain, then divide back.
        calc
          (((Fintype.card ι : ℝ) : EReal) *
              proximal_objective (fun y : PiLp (2 : ENNReal) (fun _ : ι ↦ E) ↦ g (∑ i, y i)) x (T z)) =
              proximal_objective (((Fintype.card ι : ℝ) : EReal) • g) (∑ i, x i) z := by
                simpa [T] using (scaled_objective_on_average_shift g hcard x z).symm
          _ ≤ proximal_objective (((Fintype.card ι : ℝ) : EReal) • g) (∑ i, x i) (∑ i, v i) :=
                hz (∑ i, v i)
          _ ≤ (((Fintype.card ι : ℝ) : EReal) *
                proximal_objective (fun y : PiLp (2 : ENNReal) (fun _ : ι ↦ E) ↦ g (∑ i, y i)) x v) :=
              scaled_objective_le_along_sum_fiber g hcard x v
      have hdiv :
          ((((Fintype.card ι : ℝ) : EReal) *
              proximal_objective (fun y : PiLp (2 : ENNReal) (fun _ : ι ↦ E) ↦ g (∑ i, y i)) x (T z)) /
              ((Fintype.card ι : ℝ) : EReal)) ≤
            ((((Fintype.card ι : ℝ) : EReal) *
                proximal_objective (fun y : PiLp (2 : ENNReal) (fun _ : ι ↦ E) ↦ g (∑ i, y i)) x v) /
                ((Fintype.card ι : ℝ) : EReal)) :=
        EReal.monotone_div_right_of_nonneg hs_nonneg hscaled
      rw [mul_comm (((Fintype.card ι : ℝ) : EReal))
            (proximal_objective (fun y : PiLp (2 : ENNReal) (fun _ : ι ↦ E) ↦ g (∑ i, y i)) x (T z)),
        mul_comm (((Fintype.card ι : ℝ) : EReal))
            (proximal_objective (fun y : PiLp (2 : ENNReal) (fun _ : ι ↦ E) ↦ g (∑ i, y i)) x v),
        ← EReal.mul_div_right,
        ← EReal.mul_div_right,
        EReal.div_mul_cancel hs_bot hs_top hs_zero,
        EReal.div_mul_cancel hs_bot hs_top hs_zero] at hdiv
      simpa [T] using hdiv
  · have hcoord_eq (u v : PiLp (2 : ENNReal) (fun _ : ι ↦ E)) : u = v := by
      ext i
      exact False.elim (hι ⟨i⟩)
    have huniv : (Finset.univ : Finset ι) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i _
      exact hι ⟨i⟩
    have hleft : prox[fun y : PiLp (2 : ENNReal) (fun _ : ι ↦ E) ↦ g (∑ i, y i)] x = {x} := by
      have hprox_all : ∀ u : PiLp (2 : ENNReal) (fun _ : ι ↦ E), u ∈ prox[fun y : PiLp (2 : ENNReal) (fun _ : ι ↦ E) ↦ g (∑ i, y i)] x := by
        intro u
        rw [mem_proximal_mapping_iff, isMinOn_univ_iff]
        intro v
        have huv : u = v := hcoord_eq u v
        simp [huv]
      ext u
      constructor
      · intro _
        simpa using (hcoord_eq u x)
      · intro _
        exact hprox_all u
    have hsumx : (∑ i, x i) = 0 := by
      rw [huniv, Finset.sum_empty]
    have hcard_zero : (Fintype.card ι : ℝ) = 0 := by
      change ((Finset.univ : Finset ι).card : ℝ) = 0
      rw [huniv, Finset.card_empty, Nat.cast_zero]
    have h0mem : (0 : E) ∈ prox[((Fintype.card ι : ℝ) : EReal) • g] (∑ i, x i) := by
      rw [hsumx, hcard_zero]
      exact zero_mem_prox_zero_smul g
    have hright :
        (fun z : E ↦ x + toLp 2 (fun _ : ι ↦ (1 / (Fintype.card ι : ℝ)) • (z - ∑ i, x i))) ''
          prox[((Fintype.card ι : ℝ) : EReal) • g] (∑ i, x i) = {x} := by
      ext u
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [Set.mem_singleton_iff]
        have hzero :
            (toLp 2 (fun _ : ι ↦ (1 / (Fintype.card ι : ℝ)) • (z - ∑ i, x i)) : PiLp (2 : ENNReal) (fun _ : ι ↦ E)) = 0 := by
          ext i
          exact False.elim (hι ⟨i⟩)
        change x + toLp 2 (fun _ : ι ↦ (1 / (Fintype.card ι : ℝ)) • (z - ∑ i, x i)) = x
        rw [hzero, add_zero]
      · intro hu
        rw [Set.mem_singleton_iff] at hu
        subst u
        refine ⟨0, h0mem, ?_⟩
        have hzero :
            (toLp 2 (fun _ : ι ↦ (1 / (Fintype.card ι : ℝ)) • (0 - ∑ i, x i)) : PiLp (2 : ENNReal) (fun _ : ι ↦ E)) = 0 := by
          ext i
          exact False.elim (hι ⟨i⟩)
        change x + toLp 2 (fun _ : ι ↦ (1 / (Fintype.card ι : ℝ)) • (0 - ∑ i, x i)) = x
        rw [hzero, add_zero]
    rw [hleft, hright]

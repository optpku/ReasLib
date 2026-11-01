module

public import ReasLib.Optimization.Proximal.Defs
public import ReasLib.Analysis.Convex.Function
public import ReasLib.Analysis.Convex.ProperFunction
public import ReasLib.Analysis.InnerProductSpace.Quadratic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module

@[expose] public section

noncomputable section

section
universe u
variable {E : Type u} [NormedAddCommGroup E]
open scoped Pointwise RealInnerProductSpace
variable [InnerProductSpace ℝ E]

/-- Every proximal point of a proper function belongs to its effective domain. -/
lemma proximal_point_mem_effective_domain
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f) (x : E)
    {u : E} (hu : u ∈ prox[f] x) : u ∈ effective_domain f := by
  rcases hf_proper.effective_domain_nonempty with ⟨u0, hu0_eff⟩
  have hu_min : ∀ v, proximal_objective f x u ≤ proximal_objective f x v := by
    rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hu
    exact hu
  have hu_obj : proximal_objective f x u ≤ proximal_objective f x u0 := hu_min u0
  have hu0_val : f u0 = (((f u0).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal (mem_effective_domain.mp hu0_eff).ne (hf_proper.ne_bot u0)).symm
  have hu0_obj_top : proximal_objective f x u0 < ⊤ := by
    rw [proximal_objective_apply, hu0_val]
    exact EReal.add_lt_top (EReal.coe_ne_top _) (EReal.coe_ne_top _)
  have hu_obj_top : proximal_objective f x u < ⊤ := lt_of_le_of_lt hu_obj hu0_obj_top
  have hfu_top : f u ≠ ⊤ := by
    intro hfu
    have hobj_top : proximal_objective f x u = ⊤ := by
      rw [proximal_objective_apply, hfu, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    rw [hobj_top] at hu_obj_top
    simp at hu_obj_top
  exact mem_effective_domain.mpr (lt_top_iff_ne_top.mpr hfu_top)

end

section
universe u
variable {E : Type u} [NormedAddCommGroup E]
open scoped Pointwise RealInnerProductSpace
variable [InnerProductSpace ℝ E]

/-- A singleton proximal point of a proper convex function belongs to its effective domain
and its residual gives an inner-product support inequality throughout that domain. -/
lemma proximal_singleton_support
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_convex : is_convex_function f) (x u : E) (hprox : prox[f] x = {u}) :
    u ∈ effective_domain f ∧
      ∀ y ∈ effective_domain f,
        ((inner ℝ (x - u) (y - u) : ℝ) : EReal) ≤ f y - f u := by
  have hne_bot : ∀ z ∈ effective_domain f, f z ≠ ⊥ :=
    fun z _ ↦ hf_proper.ne_bot z
  have hfconvOn : ConvexOn ℝ (effective_domain f) (fun z ↦ (f z).toReal) :=
    convexOn_toReal_of_is_convex_function hf_convex hne_bot
  have hu_mem : u ∈ prox[f] x := by simpa [hprox]
  have hu_eff : u ∈ effective_domain f :=
    proximal_point_mem_effective_domain f hf_proper x hu_mem
  refine ⟨hu_eff, ?_⟩
  intro y hy_eff
  by_cases hyu : y = u
  · subst y
    have hsupport_add : ((0 : EReal) + f u) ≤ f u := by simp
    have hzero : (0 : EReal) ≤ f u - f u :=
      (EReal.le_sub_iff_add_le (.inl (hf_proper.ne_bot u))
        (.inl (mem_effective_domain.mp hu_eff).ne)).2 hsupport_add
    simpa using hzero
  · set A : ℝ := inner ℝ (x - u) (y - u) - ((f y).toReal - (f u).toReal)
    set B : ℝ := (1 / 2 : ℝ) * ‖y - u‖ ^ (2 : ℕ)
    have hA_le_tB : ∀ {t : ℝ}, 0 < t → t ≤ 1 → A ≤ t * B := by
      intro t ht_pos ht_one
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_pos.le, ht_one⟩
      let z : E := t • y + (1 - t) • u
      have hz_eff : z ∈ effective_domain f :=
        combo_mem_effective_domain_of_is_convex_function hf_convex hy_eff hu_eff ht_mem
      have hy_val : f y = (((f y).toReal : ℝ) : EReal) :=
        (EReal.coe_toReal (mem_effective_domain.mp hy_eff).ne (hf_proper.ne_bot y)).symm
      have hu_min : proximal_objective f x u ≤ proximal_objective f x z := by
        rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hu_mem
        exact hu_mem z
      have hu_val : f u = (((f u).toReal : ℝ) : EReal) :=
        (EReal.coe_toReal (mem_effective_domain.mp hu_eff).ne (hf_proper.ne_bot u)).symm
      have hz_val : f z = (((f z).toReal : ℝ) : EReal) :=
        (EReal.coe_toReal (mem_effective_domain.mp hz_eff).ne (hf_proper.ne_bot z)).symm
      have hu_obj_real :
          (f u).toReal + (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) ≤
            (f z).toReal + (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) := by
        have hu_min' := hu_min
        rw [proximal_objective_apply, proximal_objective_apply, hu_val, hz_val] at hu_min'
        have hu_min'' :
            ((((f u).toReal + (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) : ℝ)) : EReal) ≤
              ((((f z).toReal + (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) : ℝ)) : EReal) := by
          simpa [EReal.coe_add] using hu_min'
        exact EReal.coe_le_coe_iff.mp hu_min''
      have hsum : t + (1 - t) = 1 := by linarith
      have hz_conv :
          (f z).toReal ≤ t * (f y).toReal + (1 - t) * (f u).toReal :=
        hfconvOn.2 hy_eff hu_eff ht_pos.le (sub_nonneg.mpr ht_one) hsum
      have hz_sub : z - u = t • (y - u) := by
        have hz_def : z = u + t • (y - u) := by
          dsimp [z]
          rw [smul_sub]
          module
        calc
          z - u = (u + t • (y - u)) - u := by rw [hz_def]
          _ = t • (y - u) := by abel
      have hinner_smul :
          inner ℝ (u - x) (t • (y - u)) = -t * inner ℝ (x - u) (y - u) := by
        have hinner_base : inner ℝ (u - x) (y - u) = -inner ℝ (x - u) (y - u) := by
          have hneg : u - x = -(x - u) := by abel
          rw [hneg, inner_neg_left]
        rw [inner_smul_right]
        rw [hinner_base]
        ring
      have hnorm_smul :
          (1 / 2 : ℝ) * ‖t • (y - u)‖ ^ (2 : ℕ) = t ^ (2 : ℕ) * B := by
        dsimp [B]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_pos.le]
        ring
      have hz_quad :
          (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) =
            (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) - t * inner ℝ (x - u) (y - u) +
              t ^ (2 : ℕ) * B := by
        calc
          (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) =
              (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) + inner ℝ (u - x) (z - u) +
                (1 / 2 : ℝ) * ‖z - u‖ ^ (2 : ℕ) := InnerProductSpace.half_norm_sub_sq_translate x u z
          _ = (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) - t * inner ℝ (x - u) (y - u) +
                t ^ (2 : ℕ) * B := by
            rw [hz_sub, hinner_smul, hnorm_smul]
            ring
      have hstep :
          (f u).toReal + inner ℝ (x - u) (y - u) - (f y).toReal ≤ t * B := by
        nlinarith [hu_obj_real, hz_conv, hz_quad]
      simpa [A, B, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hstep
    have hB_nonneg : 0 ≤ B := by dsimp [B]; positivity
    have hA_nonpos : A ≤ 0 := by
      by_contra hA
      have hA_pos : 0 < A := lt_of_not_ge hA
      let t : ℝ := min 1 (A / (B + 1))
      have ht_pos : 0 < t := by
        dsimp [t]
        refine lt_min (by norm_num) ?_
        exact div_pos hA_pos (by linarith)
      have ht_one : t ≤ 1 := by dsimp [t]; exact min_le_left _ _
      have hAt : A ≤ t * B := hA_le_tB ht_pos ht_one
      have ht_bound : t ≤ A / (B + 1) := by dsimp [t]; exact min_le_right _ _
      have hmul_bound : t * B ≤ A * B / (B + 1) := by
        have := mul_le_mul_of_nonneg_right ht_bound hB_nonneg
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
      have hstrict : A * B / (B + 1) < A := by
        have hden_pos : 0 < B + 1 := by linarith
        field_simp [hden_pos.ne']
        nlinarith [hA_pos, hB_nonneg]
      exact (not_lt_of_ge (le_trans hAt hmul_bound)) hstrict
    have hreal : inner ℝ (x - u) (y - u) ≤ (f y).toReal - (f u).toReal := by
      dsimp [A] at hA_nonpos
      linarith
    have hsupport_add_real :
        inner ℝ (x - u) (y - u) + (f u).toReal ≤ (f y).toReal := by linarith
    have hsupport_addE :
        (((inner ℝ (x - u) (y - u) + (f u).toReal : ℝ) : EReal)) ≤
          (((f y).toReal : ℝ) : EReal) := EReal.coe_le_coe hsupport_add_real
    have hu_val : f u = (((f u).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal (mem_effective_domain.mp hu_eff).ne (hf_proper.ne_bot u)).symm
    have hy_val : f y = (((f y).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal (mem_effective_domain.mp hy_eff).ne (hf_proper.ne_bot y)).symm
    have hsupport_add :
        ((inner ℝ (x - u) (y - u) : ℝ) : EReal) + f u ≤ f y := by
      rw [hu_val, hy_val]
      simpa [EReal.coe_add] using hsupport_addE
    exact (EReal.le_sub_iff_add_le (.inl (hf_proper.ne_bot u))
      (.inl (mem_effective_domain.mp hu_eff).ne)).2 hsupport_add

end

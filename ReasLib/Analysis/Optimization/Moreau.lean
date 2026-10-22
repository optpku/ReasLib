module

public import ReasLib.Analysis.Convex.Conjugate.Proper
public import ReasLib.Analysis.Convex.FunctionScaling
public import ReasLib.Analysis.Optimization.Proximal

universe u

noncomputable section

open InnerProductSpace (toDualMap)
open scoped Pointwise

private lemma positive_mul_sSup_range {ι : Sort*} (α : ℝ) (hα : 0 < α)
    (φ : ι → EReal) :
    sSup (Set.range fun i ↦ (α : EReal) * φ i) =
      (α : EReal) * sSup (Set.range φ) := by
  have hαE : (0 : EReal) < (α : EReal) := by exact_mod_cast hα
  have hRange :
      Set.range (fun i ↦ (α : EReal) * φ i) =
        (fun x : EReal ↦ (α : EReal) * x) '' Set.range φ := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨φ i, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
  have hMon : Monotone (fun x : EReal ↦ (α : EReal) * x) := by
    intro a b hab
    exact mul_le_mul_of_nonneg_left hab hαE.le
  have hBot : (fun x : EReal ↦ (α : EReal) * x) ⊥ = ⊥ := by
    simpa using EReal.coe_mul_bot_of_pos hα
  have hCont :
      ContinuousAt (fun x : EReal ↦ (α : EReal) * x) (sSup (Set.range φ)) := by
    simpa using
      (EReal.Tendsto.const_mul (a := (α : EReal)) (b := sSup (Set.range φ))
        continuousAt_id.tendsto
        (Or.inl (EReal.coe_ne_bot α)) (Or.inl (EReal.coe_ne_top α)))
  calc
    sSup (Set.range fun i ↦ (α : EReal) * φ i)
        = sSup ((fun x : EReal ↦ (α : EReal) * x) '' Set.range φ) := by rw [hRange]
    _ = (α : EReal) * sSup (Set.range φ) := by
      symm
      exact hMon.map_sSup_of_continuousAt (s := Set.range φ) hCont hBot

private lemma positive_mul_sub (α : ℝ) (hα : 0 < α) (a b : EReal) :
    (α : EReal) * (a - b) = (α : EReal) * a - (α : EReal) * b := by
  have hαE : (0 : EReal) ≤ (α : EReal) := by exact_mod_cast hα.le
  rw [sub_eq_add_neg, EReal.left_distrib_of_nonneg_of_ne_top hαE (EReal.coe_ne_top α),
    mul_neg, sub_eq_add_neg]

private lemma dual_pairing_eq_positive_mul_inv_smul (α : ℝ) (hα : 0 < α)
    {E : Type u} [AddCommGroup E] [Module ℝ E]
    (y : Module.Dual ℝ E) (x : E) :
    (y x : EReal) =
      (α : EReal) * ((((1 / α) • y) x : ℝ) : EReal) := by
  symm
  calc
    (α : EReal) * ((((1 / α) • y) x : ℝ) : EReal)
        = ((α * (((1 / α) • y) x : ℝ) : ℝ) : EReal) := by rw [← EReal.coe_mul]
    _ = (y x : EReal) := by
      congr 1
      simp [LinearMap.smul_apply, smul_eq_mul, one_div, hα.ne']

private theorem conjugate_function_pos_real_mul
    {E : Type u} [AddCommGroup E] [Module ℝ E]
    (f : E → EReal) (α : ℝ) (hα : 0 < α) :
    conjugate_function (fun x ↦ (α : EReal) * f x) =
      fun y ↦ (α : EReal) * conjugate_function f ((1 / α) • y) := by
  funext y
  rw [conjugate_function_apply, conjugate_function_apply]
  have hIntegrand :
      (fun x : E ↦ (y x : EReal) - (α : EReal) * f x) =
        fun x : E ↦ (α : EReal) *
          (((((1 / α) • y) x : ℝ) : EReal) - f x) := by
    funext x
    calc
      (y x : EReal) - (α : EReal) * f x
          = (α : EReal) * ((((1 / α) • y) x : ℝ) : EReal) -
              (α : EReal) * f x :=
            congrArg (fun z : EReal ↦ z - (α : EReal) * f x)
              (dual_pairing_eq_positive_mul_inv_smul α hα y x)
      _ = (α : EReal) *
            (((((1 / α) • y) x : ℝ) : EReal) - f x) := by
              rw [← positive_mul_sub α hα]
  rw [hIntegrand, positive_mul_sSup_range α hα]

private theorem conjugate_function_primal_pos_real_mul
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) (α : ℝ) (hα : 0 < α) :
    conjugate_function_primal (((α : EReal) • f)) =
      fun y ↦ (α : EReal) * (conjugate_function_primal f) ((1 / α) • y) := by
  funext y
  simpa [conjugate_function_primal_apply, Pi.smul_apply, smul_eq_mul] using
    congrFun (conjugate_function_pos_real_mul f α hα) (toDualMap ℝ E y)

private theorem proximal_mapping_smul_precompose_inv_smul
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → EReal) (lam : ℝ) (hlam : lam ≠ 0) (x : E) :
    prox[fun y : E ↦ (lam : EReal) * g (lam⁻¹ • y)] x =
      lam • prox[fun z : E ↦ g z / (lam : EReal)] (lam⁻¹ • x) := by
  let g' : E → EReal := fun z ↦ (lam : EReal) * g z
  have htransport :=
    proximal_mapping_scaling_translation g' lam⁻¹ (inv_ne_zero hlam) (0 : E) x
  have hcoeff : (lam⁻¹ ^ 2 : ℝ) * lam = lam⁻¹ := by field_simp [hlam]
  have hscale :
      (((lam⁻¹) ^ 2 : ℝ) : EReal) • g' =
        fun z : E ↦ g z / (lam : EReal) := by
    funext z
    change ((((lam⁻¹) ^ 2 : ℝ) : EReal) * ((lam : EReal) * g z)) =
      g z / (lam : EReal)
    rw [← mul_assoc]
    rw [show ((((lam⁻¹) ^ 2 : ℝ) : EReal) * (lam : EReal)) =
        ((((lam⁻¹ ^ 2 : ℝ) * lam : ℝ) : EReal)) by
      norm_num [EReal.coe_mul]]
    rw [show ((((lam⁻¹ ^ 2 : ℝ) * lam : ℝ) : EReal)) = ((lam⁻¹ : ℝ) : EReal) by
      exact_mod_cast hcoeff]
    rw [show ((lam⁻¹ : ℝ) : EReal) = (lam : EReal)⁻¹ by
      simpa using (EReal.coe_inv lam)]
    rw [div_eq_mul_inv, mul_comm]
  rw [hscale] at htransport
  simpa [g', Set.image_smul, hlam] using htransport

private lemma quadratic_translate_identity
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x u y : E) :
    (1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ) =
      (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) + inner ℝ (u - x) (y - u) +
        (1 / 2 : ℝ) * ‖y - u‖ ^ (2 : ℕ) := by
  have hyx : y - x = (y - u) + (u - x) := by abel
  have hsq :
      ‖y - x‖ ^ (2 : ℕ) =
        ‖y - u‖ ^ (2 : ℕ) + ‖u - x‖ ^ (2 : ℕ) +
          2 * inner ℝ (y - u) (u - x) := by
    rw [hyx, norm_add_sq_real]
    ring
  nlinarith [hsq, real_inner_comm (u - x) (y - u)]

private lemma proximal_point_mem_effective_domain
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

private lemma proximal_singleton_support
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
                (1 / 2 : ℝ) * ‖z - u‖ ^ (2 : ℕ) := quadratic_translate_identity x u z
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

private lemma prox_eq_singleton_of_effective_domain_and_inner_support
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f) (x u : E)
    (hu : u ∈ effective_domain f)
    (hineq : ∀ y ∈ effective_domain f,
      ((inner ℝ (x - u) (y - u) : ℝ) : EReal) ≤ f y - f u) :
    prox[f] x = {u} := by
  have hu_val : f u = (((f u).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal (mem_effective_domain.mp hu).ne (hf_proper.ne_bot u)).symm
  have hu_mem : u ∈ prox[f] x := by
    rw [mem_proximal_mapping_iff, isMinOn_univ_iff]
    intro y
    by_cases hy : y ∈ effective_domain f
    · have hy_val : f y = (((f y).toReal : ℝ) : EReal) :=
        (EReal.coe_toReal (mem_effective_domain.mp hy).ne (hf_proper.ne_bot y)).symm
      have hsupport :
          ((inner ℝ (x - u) (y - u) : ℝ) : EReal) ≤ f y - f u := hineq y hy
      have hsupport_add :
          ((inner ℝ (x - u) (y - u) : ℝ) : EReal) + f u ≤ f y :=
        (EReal.le_sub_iff_add_le (.inl (hf_proper.ne_bot u))
          (.inl (mem_effective_domain.mp hu).ne)).1 hsupport
      have hsupport_real :
          inner ℝ (x - u) (y - u) + (f u).toReal ≤ (f y).toReal := by
        have hsupport_add' := hsupport_add
        rw [hu_val, hy_val] at hsupport_add'
        have hsupport_add'' :
            (((inner ℝ (x - u) (y - u) + (f u).toReal : ℝ) : EReal)) ≤
              (((f y).toReal : ℝ) : EReal) := by
          simpa [EReal.coe_add] using hsupport_add'
        exact EReal.coe_le_coe_iff.mp hsupport_add''
      have hquad :
          (1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ) =
            (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) - inner ℝ (x - u) (y - u) +
              (1 / 2 : ℝ) * ‖y - u‖ ^ (2 : ℕ) := by
        have hinner : inner ℝ (u - x) (y - u) = -inner ℝ (x - u) (y - u) := by
          rw [inner_sub_left, inner_sub_left]
          ring
        calc
          (1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ) =
              (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) + inner ℝ (u - x) (y - u) +
                (1 / 2 : ℝ) * ‖y - u‖ ^ (2 : ℕ) := quadratic_translate_identity x u y
          _ = (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) - inner ℝ (x - u) (y - u) +
                (1 / 2 : ℝ) * ‖y - u‖ ^ (2 : ℕ) := by
                  rw [hinner]
                  ring
      have hobj_real :
          (f u).toReal + (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) ≤
            (f y).toReal + (1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ) := by
        nlinarith [hsupport_real, hquad, sq_nonneg ‖y - u‖]
      have hobjE :
          ((((f u).toReal + (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) : ℝ)) : EReal) ≤
            ((((f y).toReal + (1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ) : ℝ)) : EReal) :=
        EReal.coe_le_coe hobj_real
      change
        f u + ((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) : ℝ) : EReal)) ≤
          f y + ((((1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ) : ℝ) : EReal))
      rw [hu_val, hy_val]
      simpa [EReal.coe_add] using hobjE
    · have hfy_top : f y = ⊤ := by
        have hnot : ¬ f y < ⊤ := by simpa [effective_domain] using hy
        exact le_antisymm le_top (not_lt.mp hnot)
      rw [proximal_objective_apply, proximal_objective_apply, hfy_top,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  refine Set.eq_singleton_iff_unique_mem.2 ⟨hu_mem, ?_⟩
  intro z hz
  have hz_eff : z ∈ effective_domain f :=
    proximal_point_mem_effective_domain f hf_proper x hz
  have hz_val : f z = (((f z).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal (mem_effective_domain.mp hz_eff).ne (hf_proper.ne_bot z)).symm
  have hz_min : proximal_objective f x z ≤ proximal_objective f x u := by
    rw [mem_proximal_mapping_iff, isMinOn_univ_iff] at hz
    exact hz u
  have hz_min_real :
      (f z).toReal + (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) ≤
        (f u).toReal + (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) := by
    have hz_min' := hz_min
    rw [proximal_objective_apply, proximal_objective_apply, hz_val, hu_val] at hz_min'
    have hz_min'' :
        ((((f z).toReal + (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) : ℝ)) : EReal) ≤
          ((((f u).toReal + (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) : ℝ)) : EReal) := by
      simpa [EReal.coe_add] using hz_min'
    exact EReal.coe_le_coe_iff.mp hz_min''
  have hsupport :
      ((inner ℝ (x - u) (z - u) : ℝ) : EReal) ≤ f z - f u := hineq z hz_eff
  have hsupport_add :
      ((inner ℝ (x - u) (z - u) : ℝ) : EReal) + f u ≤ f z :=
    (EReal.le_sub_iff_add_le (.inl (hf_proper.ne_bot u))
      (.inl (mem_effective_domain.mp hu).ne)).1 hsupport
  have hsupport_real :
      inner ℝ (x - u) (z - u) + (f u).toReal ≤ (f z).toReal := by
    have hsupport_add' := hsupport_add
    rw [hu_val, hz_val] at hsupport_add'
    have hsupport_add'' :
        (((inner ℝ (x - u) (z - u) + (f u).toReal : ℝ) : EReal)) ≤
          (((f z).toReal : ℝ) : EReal) := by
      simpa [EReal.coe_add] using hsupport_add'
    exact EReal.coe_le_coe_iff.mp hsupport_add''
  have hquad :
      (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) =
        (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) - inner ℝ (x - u) (z - u) +
          (1 / 2 : ℝ) * ‖z - u‖ ^ (2 : ℕ) := by
    have hinner : inner ℝ (u - x) (z - u) = -inner ℝ (x - u) (z - u) := by
      have hneg : u - x = -(x - u) := by abel
      rw [hneg, inner_neg_left]
    calc
      (1 / 2 : ℝ) * ‖z - x‖ ^ (2 : ℕ) =
          (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) + inner ℝ (u - x) (z - u) +
            (1 / 2 : ℝ) * ‖z - u‖ ^ (2 : ℕ) := quadratic_translate_identity x u z
      _ = (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) - inner ℝ (x - u) (z - u) +
            (1 / 2 : ℝ) * ‖z - u‖ ^ (2 : ℕ) := by
              rw [hinner]
              ring
  have hgap_nonneg : 0 ≤ (1 / 2 : ℝ) * ‖z - u‖ ^ (2 : ℕ) := by positivity
  have hgap_le : (1 / 2 : ℝ) * ‖z - u‖ ^ (2 : ℕ) ≤ 0 := by
    nlinarith [hsupport_real, hquad, hz_min_real]
  have hnorm_sq : ‖z - u‖ ^ (2 : ℕ) = 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero hnorm_sq))

private lemma conjugate_function_le_pairing_sub_of_mem_subdifferential
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) (hproper : IsProperExtendedRealFunction f)
    {x : E} {g : Module.Dual ℝ E} (hg : g ∈ ∂ f(x)) :
    conjugate_function f g ≤ (g x : EReal) - f x := by
  have hx : x ∈ effective_domain f := by
    rw [mem_subdifferential] at hg
    exact hg.1
  have hne_bot : ∀ z ∈ effective_domain f, f z ≠ ⊥ := fun z _ ↦ hproper.ne_bot z
  rw [conjugate_function_apply]
  refine sSup_le ?_
  rintro _ ⟨z, rfl⟩
  by_cases hz : z ∈ effective_domain f
  · have hsub_real :
        g (z - x) ≤ (f z).toReal - (f x).toReal :=
      subgradient_eval_le_toReal_sub f x z hne_bot hx hz hg
    have hpair_real : g z - (f z).toReal ≤ g x - (f x).toReal := by
      have hlin : g (z - x) = g z - g x := by simp
      linarith [hsub_real, hlin]
    have hfx_eq : f x = (((f x).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal (ne_of_lt hx) (hproper.ne_bot x)).symm
    have hfz_eq : f z = (((f z).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal (ne_of_lt hz) (hproper.ne_bot z)).symm
    change (g z : EReal) - f z ≤ (g x : EReal) - f x
    rw [hfx_eq, hfz_eq]
    simpa [EReal.coe_sub] using EReal.coe_le_coe hpair_real
  · have hzf_top : f z = ⊤ := by
      refine le_antisymm le_top (not_lt.mp ?_)
      simpa [mem_effective_domain] using hz
    simp [hzf_top]

/-- The proximal mapping of the conjugate of a positively scaled proper closed convex function is
the residual singleton determined by its primal proximal point. -/
public theorem prox_scaled_function_conjugate_eq_singleton_residual
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (lam : {r : ℝ // 0 < r}) (x u : E)
    (hprox : prox[((lam : EReal) • f)] x = {u}) :
    prox[conjugate_function_primal ((lam : EReal) • f)] x = {x - u} := by
  let g : E → EReal := ((lam : EReal) • f)
  have hprox_g : prox[g] x = {u} := by simpa [g] using hprox
  rcases scaled_function_proper_closed_convex_of_pos f hf_proper hf_closed hf_convex lam with
    ⟨hg_proper, _, hg_convex⟩
  rcases proximal_singleton_support g hg_proper hg_convex x u hprox_g with
    ⟨hu_eff, hu_support⟩
  have hu_val : g u = (((g u).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal (mem_effective_domain.mp hu_eff).ne (hg_proper.ne_bot u)).symm
  have hsub_alg : (toDualMap ℝ E (x - u) : Module.Dual ℝ E) ∈ ∂ g(u) := by
    rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain]
    refine ⟨hu_eff, ?_⟩
    intro y hy
    have hsupport := hu_support y hy
    have hsupport_add :
        ((inner ℝ (x - u) (y - u) : ℝ) : EReal) + g u ≤ g y :=
      (EReal.le_sub_iff_add_le (.inl (hg_proper.ne_bot u))
        (.inl (mem_effective_domain.mp hu_eff).ne)).1 hsupport
    change g y ≥ g u + ((((toDualMap ℝ E (x - u) : Module.Dual ℝ E) (y - u) : ℝ) : EReal))
    simpa [InnerProductSpace.toDualMap_apply_apply, ge_iff_le,
      inner_sub_left, add_comm, add_left_comm, add_assoc] using hsupport_add
  have hconj_le :
      conjugate_function g (toDualMap ℝ E (x - u) : Module.Dual ℝ E) ≤
        (toDualMap ℝ E (x - u) u : EReal) - g u :=
    conjugate_function_le_pairing_sub_of_mem_subdifferential g hg_proper hsub_alg
  have hfenchel_lower :
      (toDualMap ℝ E (x - u) u : EReal) ≤
        g u + conjugate_function g (toDualMap ℝ E (x - u) : Module.Dual ℝ E) := by
    simpa [ge_iff_le] using
      (fenchel_inequality g u (toDualMap ℝ E (x - u) : Module.Dual ℝ E) hg_proper)
  have hfenchel_upper :
      conjugate_function g (toDualMap ℝ E (x - u) : Module.Dual ℝ E) + g u ≤
        (toDualMap ℝ E (x - u) u : EReal) := EReal.add_le_of_le_sub hconj_le
  have hfenchel_eq :
      (toDualMap ℝ E (x - u) u : EReal) =
        g u + conjugate_function g (toDualMap ℝ E (x - u) : Module.Dual ℝ E) :=
    le_antisymm hfenchel_lower (by simpa [add_comm] using hfenchel_upper)
  rw [hu_val] at hfenchel_eq
  have hdual_point_eq :
      (conjugate_function_primal g) (x - u) =
        (((inner ℝ (x - u) u - (g u).toReal : ℝ)) : EReal) := by
    rw [conjugate_function_primal_apply]
    have hsum :
        conjugate_function g (toDualMap ℝ E (x - u) : Module.Dual ℝ E) +
          (((g u).toReal : ℝ) : EReal) =
          (toDualMap ℝ E (x - u) u : EReal) := by
      rw [add_comm]
      exact hfenchel_eq.symm
    have htmp :
        conjugate_function g (toDualMap ℝ E (x - u) : Module.Dual ℝ E) =
          (toDualMap ℝ E (x - u) u : EReal) - (((g u).toReal : ℝ) : EReal) := by
      calc
        conjugate_function g (toDualMap ℝ E (x - u) : Module.Dual ℝ E) =
            conjugate_function g (toDualMap ℝ E (x - u) : Module.Dual ℝ E) +
              (((g u).toReal : ℝ) : EReal) - (((g u).toReal : ℝ) : EReal) := by
              simpa using
                (EReal.add_sub_cancel_right
                  (a := conjugate_function g (toDualMap ℝ E (x - u) : Module.Dual ℝ E))
                  (b := (g u).toReal)).symm
        _ = (toDualMap ℝ E (x - u) u : EReal) -
              (((g u).toReal : ℝ) : EReal) := by rw [hsum]
    have htmp' :
        conjugate_function g (toDualMap ℝ E (x - u) : Module.Dual ℝ E) =
          ((inner ℝ (x - u) u : ℝ) : EReal) - (((g u).toReal : ℝ) : EReal) := by
      simpa only [InnerProductSpace.toDualMap_apply_apply] using htmp
    simpa only [EReal.coe_sub] using htmp'
  have hx_sub_u_eff : x - u ∈ effective_domain (conjugate_function_primal g) := by
    rw [mem_effective_domain, hdual_point_eq]
    exact EReal.coe_lt_top _
  have hg_dual_proper : IsProperExtendedRealFunction (conjugate_function_primal g) :=
    conjugate_function_primal_proper_of_proper_convex g hg_proper hg_convex
  have hx_sub_u_val :
      (conjugate_function_primal g) (x - u) =
        (((((conjugate_function_primal g) (x - u)).toReal : ℝ) : EReal)) :=
    (EReal.coe_toReal (mem_effective_domain.mp hx_sub_u_eff).ne
      (hg_dual_proper.ne_bot (x - u))).symm
  have hsupport_dual :
      ∀ z ∈ effective_domain (conjugate_function_primal g),
        ((inner ℝ (u) (z - (x - u)) : ℝ) : EReal) ≤
          (conjugate_function_primal g) z - (conjugate_function_primal g) (x - u) := by
    intro z hz_eff
    have hz_val :
        (conjugate_function_primal g) z =
          (((((conjugate_function_primal g) z).toReal : ℝ) : EReal)) :=
      (EReal.coe_toReal (mem_effective_domain.mp hz_eff).ne
        (hg_dual_proper.ne_bot z)).symm
    have hfenchel_z :
        ((inner ℝ z u : ℝ) : EReal) ≤ g u + (conjugate_function_primal g) z := by
      simpa [ge_iff_le, add_comm, conjugate_function_primal_apply,
        InnerProductSpace.toDualMap_apply_apply] using
        (fenchel_inequality g u (toDualMap ℝ E z) hg_proper)
    have hfenchel_z_real :
        inner ℝ z u ≤ (g u).toReal + ((conjugate_function_primal g z).toReal) := by
      rw [hu_val, hz_val, ← EReal.coe_add] at hfenchel_z
      exact EReal.coe_le_coe_iff.mp hfenchel_z
    have hx_sub_u_real :
        ((conjugate_function_primal g) (x - u)).toReal =
          inner ℝ (x - u) u - (g u).toReal := by
      exact congrArg EReal.toReal hdual_point_eq
    have hinner_sub :
        inner ℝ u (z - (x - u)) = inner ℝ z u - inner ℝ (x - u) u := by
      rw [inner_sub_right, real_inner_comm u z, real_inner_comm u (x - u)]
    have hsupport_real :
        inner ℝ u (z - (x - u)) ≤
          ((conjugate_function_primal g z).toReal) -
            ((conjugate_function_primal g) (x - u)).toReal := by
      nlinarith [hfenchel_z_real, hx_sub_u_real, hinner_sub]
    have hsupport_realE :
        ((inner ℝ u (z - (x - u)) : ℝ) : EReal) ≤
          (((((conjugate_function_primal g z).toReal -
              ((conjugate_function_primal g) (x - u)).toReal : ℝ)) : EReal)) :=
      EReal.coe_le_coe hsupport_real
    rw [hz_val, hx_sub_u_val]
    simpa [EReal.coe_sub, sub_sub_cancel] using hsupport_realE
  have hdual_singleton :
      prox[conjugate_function_primal g] x = {x - u} :=
    prox_eq_singleton_of_effective_domain_and_inner_support
      (conjugate_function_primal g) hg_dual_proper x (x - u)
      hx_sub_u_eff (by simpa [sub_sub_cancel] using hsupport_dual)
  simpa [g] using hdual_singleton

/-- Dividing the primal Fenchel conjugate by a positive scalar is reciprocal scaling. -/
public theorem conjugate_div_eq_inv_pos_smul
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) (μ : {r : ℝ // 0 < r}) :
    (fun y : E ↦ (conjugate_function_primal f) y / (μ : EReal)) =
      ((((1 / (μ : ℝ) : ℝ) : EReal) • (conjugate_function_primal f))) := by
  funext y
  change (conjugate_function_primal f) y / (μ : EReal) =
    (((1 / (μ : ℝ) : ℝ) : EReal) * (conjugate_function_primal f) y)
  rw [div_eq_mul_inv]
  have hrecip : (((1 / (μ : ℝ) : ℝ) : EReal)) = (μ : EReal)⁻¹ := by
    simpa [one_div] using (EReal.coe_inv (μ : ℝ))
  rw [mul_comm, ← hrecip]

/-- The conjugate proximal point at the reciprocal-scaled base point is the scaled primal
residual. -/
public theorem dual_moreau_prox_eq_singleton
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (μ : {r : ℝ // 0 < r}) (x u : E)
    (hprox : prox[((μ : EReal) • f)] x = {u}) :
    prox[((((1 / (μ : ℝ) : ℝ) : EReal) • (conjugate_function_primal f)))]
        ((μ : ℝ)⁻¹ • x) = {((μ : ℝ)⁻¹ • (x - u))} := by
  have hdual_singleton :
      prox[conjugate_function_primal ((μ : EReal) • f)] x = {x - u} :=
    prox_scaled_function_conjugate_eq_singleton_residual
      f hf_proper hf_closed hf_convex μ x u hprox
  have htransport :
      (μ : ℝ) • prox[fun y ↦ (conjugate_function_primal f) y / (μ : EReal)]
        ((μ : ℝ)⁻¹ • x) = {x - u} := by
    calc
      (μ : ℝ) • prox[fun y ↦ (conjugate_function_primal f) y / (μ : EReal)]
        ((μ : ℝ)⁻¹ • x)
          = prox[conjugate_function_primal ((μ : EReal) • f)] x := by
            symm
            rw [conjugate_function_primal_pos_real_mul f (μ : ℝ) μ.2]
            simpa [smul_eq_mul] using
              proximal_mapping_smul_precompose_inv_smul
                (g := conjugate_function_primal f) (lam := (μ : ℝ))
                (ne_of_gt μ.2) x
      _ = {x - u} := hdual_singleton
  have hdescaled :
      prox[fun y ↦ (conjugate_function_primal f) y / (μ : EReal)]
          ((μ : ℝ)⁻¹ • x) = {((μ : ℝ)⁻¹ • (x - u))} := by
    ext z
    have hμ : (μ : ℝ) ≠ 0 := ne_of_gt μ.2
    have hsmul :
        (μ : ℝ) • z ∈ (μ : ℝ) •
            prox[fun y ↦ (conjugate_function_primal f) y / (μ : EReal)]
              ((μ : ℝ)⁻¹ • x) ↔
          z ∈ prox[fun y ↦ (conjugate_function_primal f) y / (μ : EReal)]
            ((μ : ℝ)⁻¹ • x) := by
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ (a := (μ : ℝ))
        (A := prox[fun y ↦ (conjugate_function_primal f) y / (μ : EReal)]
          ((μ : ℝ)⁻¹ • x)) (x := (μ : ℝ) • z) (ha := hμ)]
      simpa [smul_smul, inv_mul_cancel₀ hμ]
    calc
      z ∈ prox[fun y ↦ (conjugate_function_primal f) y / (μ : EReal)]
          ((μ : ℝ)⁻¹ • x) ↔
        (μ : ℝ) • z ∈ (μ : ℝ) •
          prox[fun y ↦ (conjugate_function_primal f) y / (μ : EReal)]
            ((μ : ℝ)⁻¹ • x) := by
              simpa using hsmul.symm
      _ ↔ (μ : ℝ) • z ∈ {x - u} := by rw [htransport]
      _ ↔ z ∈ {((μ : ℝ)⁻¹ • (x - u))} := by
            simp only [Set.mem_singleton_iff]
            constructor
            · intro hz
              rw [← hz]
              simpa [smul_smul, inv_mul_cancel₀ hμ]
            · intro hz
              rw [hz]
              simpa [smul_smul, mul_inv_cancel₀ hμ]
  simpa [conjugate_div_eq_inv_pos_smul] using hdescaled

/-- The proximal mappings of a positively scaled proper closed convex function and its conjugate
satisfy the set-valued Moreau decomposition. -/
public theorem prox_scaled_conjugate_sum_eq_singleton
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (lam : {r : ℝ // 0 < r}) (x : E) :
    prox[((lam : EReal) • f)] x +
      (lam : ℝ) •
        prox[fun y ↦ (conjugate_function_primal f) y / (lam : EReal)]
          ((lam : ℝ)⁻¹ • x) = {x} := by
  rcases scaled_function_proper_closed_convex_of_pos f hf_proper hf_closed hf_convex lam with
    ⟨hscaled_proper, hscaled_closed, hscaled_convex⟩
  rcases prox_eq_singleton_of_proper_closed_convex (((lam : EReal) • f))
      hscaled_proper hscaled_closed hscaled_convex x with ⟨u, hu⟩
  have hdual_singleton :
      prox[conjugate_function_primal ((lam : EReal) • f)] x = {x - u} :=
    prox_scaled_function_conjugate_eq_singleton_residual
      f hf_proper hf_closed hf_convex lam x u hu
  have hdual_transport :
      (lam : ℝ) •
          prox[fun y ↦ (conjugate_function_primal f) y / (lam : EReal)]
            ((lam : ℝ)⁻¹ • x) = {x - u} := by
    calc
      (lam : ℝ) •
          prox[fun y ↦ (conjugate_function_primal f) y / (lam : EReal)]
            ((lam : ℝ)⁻¹ • x)
          = prox[conjugate_function_primal ((lam : EReal) • f)] x := by
            symm
            rw [conjugate_function_primal_pos_real_mul f (lam : ℝ) lam.2]
            simpa [smul_eq_mul] using
              proximal_mapping_smul_precompose_inv_smul
                (conjugate_function_primal f) (lam : ℝ) (ne_of_gt lam.2) x
      _ = {x - u} := hdual_singleton
  calc
    prox[((lam : EReal) • f)] x +
        (lam : ℝ) •
          prox[fun y ↦ (conjugate_function_primal f) y / (lam : EReal)]
            ((lam : ℝ)⁻¹ • x)
        = {u} + {x - u} := by rw [hu, hdual_transport]
    _ = {x} := by
      ext z
      simp [sub_eq_add_neg, add_left_comm]

end

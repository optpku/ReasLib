/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yuhao Jiang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polar
public import ReasLib.Analysis.Convex.Polar.Bipolar
public import ReasLib.Analysis.Convex.Gauge

/-!
# Fenchel conjugates of Minkowski gauges

Under the evaluation pairing, the conjugate of the extended-real Minkowski
gauge of a nonempty set is the indicator of its polar. An analogous formula
holds for the real-valued gauge of an absorbent set. For a closed convex set
containing the origin in a locally convex space, the bipolar identity
identifies the gauge of each polar partner with the support function of the
other.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 15.
-/

@[expose] public section

open scoped Pointwise

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem minkowskiGauge_smul_le_scale {C : Set E} {x : E} (hx : x ∈ C)
    {t : ℝ} (ht : 0 < t) : minkowskiGauge C (t • x) ≤ (t : EReal) := by
  rw [minkowskiGauge_eq_sInf]
  exact sInf_le ⟨t, ⟨ht, ⟨x, hx, rfl⟩⟩, rfl⟩


/-- For a nonempty set, the Fenchel conjugate of its extended-real Minkowski gauge
under evaluation is the extended indicator of its algebraic polar. -/
theorem fenchelConjugateBilin_minkowskiGauge_eq_indicator_polar {C : Set E}
    (hC : C.Nonempty) :
    fenchelConjugateBilin (LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ)) (minkowskiGauge C) =
      extendedIndicator (polar C) := by
  funext φ
  rw [fenchelConjugateBilin_apply]
  change sSup (Set.range fun x => (φ x : EReal) - minkowskiGauge C x) = _
  let S := Set.range fun x => (φ x : EReal) - minkowskiGauge C x
  change sSup S = _
  have scale_le (x : E) (hx : x ∈ C) (t : ℝ) (ht : 0 < t) :
      (↑(t * (φ x - 1)) : EReal) ≤ sSup S := by
    calc
      (↑(t * (φ x - 1)) : EReal) = (φ (t • x) : EReal) - (t : EReal) := by
        rw [← EReal.coe_sub]
        congr 1
        simp [smul_eq_mul, mul_sub]
      _ ≤ (φ (t • x) : EReal) - minkowskiGauge C (t • x) :=
        EReal.sub_le_sub le_rfl (minkowskiGauge_smul_le_scale hx ht)
      _ ≤ sSup S := le_sSup ⟨t • x, rfl⟩
  by_cases hφ : φ ∈ polar C
  · rw [extendedIndicator_of_mem hφ]
    apply le_antisymm
    · refine sSup_le ?_
      rintro _ ⟨x, rfl⟩
      have hle : (φ x : EReal) ≤ minkowskiGauge C x := by
        rw [minkowskiGauge_eq_sInf]
        refine le_sInf ?_
        rintro _ ⟨t, ⟨ht, ⟨z, hz, rfl⟩⟩, rfl⟩
        apply EReal.coe_le_coe
        have h := mul_le_mul_of_nonneg_left (mem_polar_iff.mp hφ z hz) ht.le
        simpa [smul_eq_mul] using h
      calc
        (φ x : EReal) - minkowskiGauge C x ≤ (φ x : EReal) - (φ x : EReal) :=
          EReal.sub_le_sub le_rfl hle
        _ = 0 := by rw [← EReal.coe_sub, sub_self, EReal.coe_zero]
    · obtain ⟨x, hx⟩ := hC
      by_contra! hlt
      generalize hS : sSup S = b at hlt
      induction b using EReal.rec with
      | bot =>
          have h := scale_le x hx 1 zero_lt_one
          rw [hS] at h
          exact (EReal.bot_lt_coe _).not_ge h
      | coe r =>
          have hr : r < 0 := EReal.coe_neg'.mp hlt
          let d : ℝ := |φ x - 1| + 1
          have hd : 0 < d := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
          let t := (-r) / d
          have ht : 0 < t := div_pos (neg_pos.mpr hr) hd
          have heq : t * d = -r := div_mul_cancel₀ _ hd.ne'
          have hneg : -d < φ x - 1 := by
            dsimp [d]
            rw [neg_add, ← sub_eq_add_neg]
            exact (sub_lt_self _ zero_lt_one).trans_le (neg_abs_le _)
          have hrt : r < t * (φ x - 1) := by
            calc
              r = t * (-d) := by rw [mul_neg, heq, neg_neg]
              _ < t * (φ x - 1) := mul_lt_mul_of_pos_left hneg ht
          have h := scale_le x hx t ht
          rw [hS] at h
          exact (EReal.coe_lt_coe hrt).not_ge h
      | top => exact (not_lt_of_ge le_top) hlt
  · rw [extendedIndicator_of_not_mem hφ]
    have hex : ∃ x ∈ C, 1 < φ x := by
      by_contra! hn
      exact hφ (mem_polar_iff.mpr hn)
    obtain ⟨x, hx, hpos⟩ := hex
    apply top_unique
    by_contra! hlt
    generalize hS : sSup S = b at hlt
    induction b using EReal.rec with
    | bot =>
        have h := scale_le x hx 1 zero_lt_one
        rw [hS] at h
        exact (EReal.bot_lt_coe _).not_ge h
    | coe r =>
        obtain ⟨t, ht, hrt⟩ := exists_pos_lt_mul (sub_pos.mpr hpos) r
        have h := scale_le x hx t ht
        rw [hS] at h
        exact (EReal.coe_lt_coe hrt).not_ge h
    | top => exact (lt_irrefl _ hlt).elim


/-- The evaluation biconjugate of the Minkowski gauge of a nonempty set is the
conjugate of the extended indicator of its algebraic polar under flipped evaluation. -/
theorem fenchelBiconjugate_minkowskiGauge_eq_fenchelConjugate_indicator_polar {C : Set E}
    (hC : C.Nonempty) :
    let p := LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ)
    fenchelConjugateBilin p.flip (fenchelConjugateBilin p (minkowskiGauge C)) =
      fenchelConjugateBilin p.flip (extendedIndicator (polar C)) := by
  dsimp
  rw [fenchelConjugateBilin_minkowskiGauge_eq_indicator_polar hC]

/-- If `φ ∉ polar C`, then `fenchelConjugateBilin (eval) (gauge C) φ = ⊤`. -/
private lemma conjugate_gauge_eq_top_of_not_mem_polar {C : Set E} {φ : Module.Dual ℝ E}
    (hφ : φ ∉ polar (E := E) C) :
    fenchelConjugateBilin (LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ))
        (fun x => (gauge C x : EReal)) φ = ⊤ := by
  classical
  let p := LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ)
  have hex : ∃ x ∈ C, 1 < φ x := by
    by_contra! hn
    exact hφ (mem_polar_iff.mpr hn)
  obtain ⟨x₀, hx₀C, hx₀⟩ := hex
  unfold fenchelConjugateBilin
  refine (sSup_eq_top).2 ?_
  intro b hb
  induction b using EReal.rec with
  | bot =>
      refine ⟨(0 : EReal), ⟨0, by simp⟩, by simp⟩
  | coe r =>
      have hx₀' : 0 < φ x₀ - 1 := sub_pos.2 hx₀
      obtain ⟨n : ℕ, hn⟩ : ∃ n : ℕ, r / (φ x₀ - 1) < n := exists_nat_gt (r / (φ x₀ - 1))
      have hr : r < (n : ℝ) * (φ x₀ - 1) := by
        have : r / (φ x₀ - 1) < (n : ℝ) := by simpa using hn
        exact (div_lt_iff₀ hx₀').1 this
      have hgauge₀ : gauge C x₀ ≤ 1 := gauge_le_one_of_mem hx₀C
      have hgauge : gauge C ((n : ℝ) • x₀) ≤ (n : ℝ) := by
        have hn_nonneg : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.cast_nonneg n)
        calc
          gauge C ((n : ℝ) • x₀) = (n : ℝ) * gauge C x₀ := by
            simpa [smul_eq_mul] using (gauge_smul_of_nonneg (s := C) (x := x₀) hn_nonneg)
          _ ≤ (n : ℝ) * (1 : ℝ) := mul_le_mul_of_nonneg_left hgauge₀ hn_nonneg
          _ = (n : ℝ) := by simp
      have hphi : φ ((n : ℝ) • x₀) = (n : ℝ) * φ x₀ := by
        simp [smul_eq_mul]
      have hsub : (n : ℝ) * φ x₀ - (n : ℝ) ≤ φ ((n : ℝ) • x₀) - gauge C ((n : ℝ) • x₀) := by
        -- Use monotonicity of subtraction in the second argument.
        simpa [hphi] using
          (sub_le_sub_left hgauge ((n : ℝ) * φ x₀))
      have hr' : r < (n : ℝ) * φ x₀ - (n : ℝ) := by
        simpa [mul_sub, mul_one] using hr
      have hlt : (r : EReal) < ((φ ((n : ℝ) • x₀) - gauge C ((n : ℝ) • x₀) : ℝ) : EReal) := by
        have hrE : (r : EReal) < (( (n : ℝ) * φ x₀ - (n : ℝ) : ℝ) : EReal) :=
          EReal.coe_lt_coe hr'
        have hsubE :
            (( (n : ℝ) * φ x₀ - (n : ℝ) : ℝ) : EReal) ≤
              ((φ ((n : ℝ) • x₀) - gauge C ((n : ℝ) • x₀) : ℝ) : EReal) :=
          EReal.coe_le_coe hsub
        exact lt_of_lt_of_le hrE hsubE
      refine ⟨(p ((n : ℝ) • x₀) φ : EReal) - (gauge C ((n : ℝ) • x₀) : EReal), ?_, ?_⟩
      · exact ⟨(n : ℝ) • x₀, rfl⟩
      ·
        simpa [p, LinearMap.applyₗ_apply_apply, EReal.coe_sub, hphi] using hlt
  | top =>
      cases (lt_irrefl (⊤ : EReal) hb)

/-- The evaluation conjugate of the real-valued gauge of an absorbent set vanishes
at every functional in its algebraic polar. -/
private lemma conjugate_gauge_eq_zero_of_mem_polar {C : Set E} (hCabs : Absorbent ℝ C)
    {φ : Module.Dual ℝ E} (hφ : φ ∈ polar (E := E) C) :
    fenchelConjugateBilin (LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ))
        (fun x => (gauge C x : EReal)) φ = 0 := by
  obtain ⟨_, _, x, hx, _⟩ := hCabs.gauge_set_nonempty (x := (0 : E))
  rw [← show minkowskiGauge C = (fun x => (gauge C x : EReal)) from
    funext (minkowskiGauge_eq_coe_gauge_of_absorbent C hCabs)]
  exact (congrFun (fenchelConjugateBilin_minkowskiGauge_eq_indicator_polar ⟨x, hx⟩) φ).trans
    (extendedIndicator_of_mem hφ)

/-- The Fenchel conjugate of the (real-valued) gauge is the `EReal` indicator of `polar C`,
assuming `C` is absorbent. -/
lemma fenchelConjugateBilin_gauge_eq_indicator_polar {C : Set E} (hCabs : Absorbent ℝ C) :
    fenchelConjugateBilin (LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ))
        (fun x => (gauge C x : EReal)) =
      extendedIndicator (polar (E := E) C) := by
  funext φ
  by_cases hφ : φ ∈ polar (E := E) C
  · rw [extendedIndicator_of_mem hφ]
    exact conjugate_gauge_eq_zero_of_mem_polar hCabs hφ
  · rw [extendedIndicator_of_not_mem hφ]
    exact conjugate_gauge_eq_top_of_not_mem_polar hφ

/-- For an absorbent set, the evaluation biconjugate of its real-valued gauge coerced
to `EReal` is the conjugate of the extended indicator of its algebraic polar under
flipped evaluation. -/
theorem fenchelBiconjugate_gauge_eq_fenchelConjugate_indicator_polar {C : Set E}
    (hCabs : Absorbent ℝ C) :
    let p := LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ)
    fenchelConjugateBilin p.flip (fenchelConjugateBilin p (fun x => (gauge C x : EReal))) =
      fenchelConjugateBilin p.flip (extendedIndicator (polar (E := E) C)) := by
  classical
  dsimp
  rw [fenchelConjugateBilin_gauge_eq_indicator_polar (C := C) hCabs]

/-- The `EReal`-valued gauge of a closed convex set containing `0` agrees with the support function
of its polar set. -/
lemma minkowskiGauge_eq_conjugate_indicator_polar
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {C : Set E} (hCclosed : IsClosed C) (hCconv : Convex ℝ C) (hC0 : (0 : E) ∈ C) :
    let p := LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ)
    (fun x : E => minkowskiGauge (H := E) C x) =
      fenchelConjugateBilin p.flip
        (extendedIndicator (polar (E := E) C)) := by
  classical
  intro p
  funext x
  -- Reduce both sides to `sSup {φ x | φ ∈ polar C}`.
  have hbip : {x : E | ∀ φ ∈ polar (E := E) C, φ x ≤ 1} = C :=
    section14_bipolar_eq_of_closed_convex (E := E) hCclosed hCconv hC0
  have hEgauge :
      minkowskiGauge (H := E) C x =
        sSup ((fun φ : Module.Dual ℝ E => (φ x : EReal)) '' polar (E := E) C) := by
    -- Set `μ := sSup {φ x | φ ∈ polar C}` and show `μ = egauge C x` by a `≤`-sandwich.
    set μ : EReal :=
      sSup ((fun φ : Module.Dual ℝ E => (φ x : EReal)) '' polar (E := E) C) with hμ
    have hμle : μ ≤ minkowskiGauge (H := E) C x := by
      -- Any admissible scaling `r` bounds all `φ x`, hence also `μ`.
      refine le_sInf ?_
      rintro _ ⟨r, ⟨hrpos, hxmem⟩, rfl⟩
      have hall : ∀ b ∈ (fun φ : Module.Dual ℝ E => (φ x : EReal)) '' polar (E := E) C,
          b ≤ (r : EReal) := by
        rintro _ ⟨φ, hφ, rfl⟩
        rcases hxmem with ⟨y, hyC, rfl⟩
        have hφy : φ y ≤ 1 :=
          (mem_polar_iff (E := E) (C := C) (φ := φ)).1 hφ y hyC
        have hmul : r * φ y ≤ r * (1 : ℝ) :=
          mul_le_mul_of_nonneg_left hφy (le_of_lt hrpos)
        have : φ (r • y) ≤ r := by
          simpa [smul_eq_mul, mul_assoc, mul_one] using hmul
        exact EReal.coe_le_coe this
      have : μ ≤ (r : EReal) := sSup_le hall
      simpa [hμ] using this
    have hleμ : minkowskiGauge (H := E) C x ≤ μ := by
      -- For any real `z > μ`, we have `x ∈ z • C`, hence `egauge C x ≤ z`. Conclude by
      -- `EReal.le_of_forall_lt_iff_le`.
      have h0polar : (0 : Module.Dual ℝ E) ∈ polar (E := E) C :=
        (convex_polar_and_zero_mem (E := E) (C := C)).2
      have h0mem :
          (0 : EReal) ∈ (fun φ : Module.Dual ℝ E => (φ x : EReal)) '' polar (E := E) C := by
        refine ⟨0, h0polar, ?_⟩
        simp
      have h0leμ : (0 : EReal) ≤ μ := by simpa [hμ] using (le_sSup h0mem)
      -- Use the real upper-approximation lemma for `EReal`.
      have hz : ∀ z : ℝ, μ < z → minkowskiGauge (H := E) C x ≤ (z : EReal) := by
        intro z hz
        have hz0E : (0 : EReal) < (z : EReal) := lt_of_le_of_lt h0leμ hz
        have hz0 : (0 : ℝ) < z := by
          simpa using (EReal.coe_lt_coe_iff).1 (by simpa using hz0E)
        have hforall : ∀ φ ∈ polar (E := E) C, φ x ≤ z := by
          intro φ hφ
          have hmem :
              (φ x : EReal) ∈ (fun φ : Module.Dual ℝ E => (φ x : EReal)) '' polar (E := E) C :=
            ⟨φ, hφ, rfl⟩
          -- `φ x ≤ μ < z`, hence `φ x ≤ z`.
          have : (φ x : EReal) ≤ (z : EReal) := (le_trans (le_sSup hmem) hz.le)
          exact (EReal.coe_le_coe_iff).1 (by simpa using this)
        have hxz : x ∈ z • C :=
          (mem_smul_iff_forall_polar_le (E := E) (C := C) hbip (r := z) hz0
              (x := x)).2 hforall
        have hzmem : (z : EReal) ∈
            (fun r : ℝ => (r : EReal)) '' {r : ℝ | 0 < r ∧ x ∈ r • C} := by
          refine ⟨z, ⟨hz0, hxz⟩, rfl⟩
        simpa [minkowskiGauge_eq_sInf] using (sInf_le hzmem)
      -- Turn the `∀ z, μ < z → ...` into `egauge ≤ μ`.
      exact
        (EReal.le_of_forall_lt_iff_le (x := μ) (y := minkowskiGauge (H := E) C x)).1 hz
    exact (hleμ.antisymm hμle)
  rw [hEgauge]
  exact (fenchelConjugateBilin_indicator_apply p.flip (polar C) x).symm

/-- If `C` contains zero, the `EReal`-valued gauge of its polar agrees with the support
function of `C`. -/
lemma minkowskiGauge_polar_eq_conjugate_indicator
    {C : Set E} (hC0 : (0 : E) ∈ C) :
    let p := LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ)
    (fun φ : Module.Dual ℝ E => minkowskiGauge (H := Module.Dual ℝ E) (polar (E := E) C) φ) =
      fenchelConjugateBilin p (extendedIndicator C) := by
  classical
  intro p
  funext φ
  -- Reduce both sides to `sSup {φ x | x ∈ C}`.
  have hEgauge :
      minkowskiGauge (H := Module.Dual ℝ E) (polar (E := E) C) φ =
        sSup ((fun x : E => (φ x : EReal)) '' C) := by
    set μ : EReal := sSup ((fun x : E => (φ x : EReal)) '' C) with hμ
    have hμle : μ ≤ minkowskiGauge (H := Module.Dual ℝ E) (polar (E := E) C) φ := by
      refine le_sInf ?_
      rintro _ ⟨r, ⟨hrpos, hφmem⟩, rfl⟩
      have hall : ∀ x ∈ C, (φ x : EReal) ≤ (r : EReal) := by
        intro x hx
        have hxle : φ x ≤ r :=
          (mem_smul_polar_iff_forall_le (E := E) (C := C) (r := r) hrpos (φ := φ)).1
            hφmem x hx
        exact EReal.coe_le_coe hxle
      have : μ ≤ (r : EReal) := by
        refine sSup_le ?_
        rintro _ ⟨x, hx, rfl⟩
        exact hall x hx
      simpa [hμ] using this
    have hleμ : minkowskiGauge (H := Module.Dual ℝ E) (polar (E := E) C) φ ≤ μ := by
      -- Approximate `μ` from above by reals `z > μ`, as in the primal case.
      have h0mem : (0 : EReal) ∈ (fun x : E => (φ x : EReal)) '' C := by
        refine ⟨0, hC0, ?_⟩
        simp
      have h0leμ : (0 : EReal) ≤ μ := by simpa [hμ] using (le_sSup h0mem)
      have hz :
          ∀ z : ℝ, μ < z → minkowskiGauge (H := Module.Dual ℝ E) (polar (E := E) C) φ ≤
            (z : EReal) := by
        intro z hz
        have hz0E : (0 : EReal) < (z : EReal) := lt_of_le_of_lt h0leμ hz
        have hz0 : (0 : ℝ) < z := by
          simpa using (EReal.coe_lt_coe_iff).1 (by simpa using hz0E)
        have hall : ∀ x ∈ C, φ x ≤ z := by
          intro x hx
          have hmem : (φ x : EReal) ∈ (fun x : E => (φ x : EReal)) '' C := ⟨x, hx, rfl⟩
          have : (φ x : EReal) ≤ (z : EReal) := (le_trans (le_sSup hmem) hz.le)
          exact (EReal.coe_le_coe_iff).1 (by simpa using this)
        have hφz : φ ∈ z • polar (E := E) C :=
          (mem_smul_polar_iff_forall_le (E := E) (C := C) (r := z) hz0 (φ := φ)).2 hall
        have hzmem :
            (z : EReal) ∈
              (fun r : ℝ => (r : EReal)) '' {r : ℝ | 0 < r ∧ φ ∈ r • polar (E := E) C} := by
          refine ⟨z, ⟨hz0, hφz⟩, rfl⟩
        simpa [minkowskiGauge_eq_sInf] using (sInf_le hzmem)
      exact
        (EReal.le_of_forall_lt_iff_le (x := μ)
              (y := minkowskiGauge (H := Module.Dual ℝ E) (polar (E := E) C) φ)).1
          hz
    exact (hleμ.antisymm hμle)
  rw [hEgauge]
  exact (fenchelConjugateBilin_indicator_apply p C φ).symm

/-- For a closed convex set `C` containing the origin, the polar `C^∘` is
weakly closed, convex, and contains the origin, and the bipolar identity `C^{∘∘} = C` holds.
The gauge function of `C` is the support function of `C^∘`. Dually, the gauge function of `C^∘`
is the support function of `C`. -/
theorem polar_bipolar_and_gauge_eq_support
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {C : Set E} :
    IsClosed C → Convex ℝ C → (0 : E) ∈ C →
      (@IsClosed (Module.Dual.WeakEval E) (WeakBilin.instTopologicalSpace _) (polar C) ∧ Convex ℝ (polar (E := E) C) ∧
          (0 : Module.Dual ℝ E) ∈ polar (E := E) C) ∧
        {x : E | ∀ φ ∈ polar (E := E) C, φ x ≤ 1} = C ∧
          (let p := LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ)
          (fun x : E => minkowskiGauge (H := E) C x) =
              fenchelConjugateBilin p.flip
                (extendedIndicator (polar (E := E) C)) ∧
            (fun φ : Module.Dual ℝ E =>
                minkowskiGauge (H := Module.Dual ℝ E) (polar (E := E) C) φ) =
              fenchelConjugateBilin p (extendedIndicator C)) := by
  intro hCclosed hCconv hC0
  refine ⟨?_, ?_⟩
  ·
    have hconv0 := convex_polar_and_zero_mem (E := E) (C := C)
    refine ⟨isClosed_polar (E := E) C, hconv0.1, hconv0.2⟩
  · refine ⟨section14_bipolar_eq_of_closed_convex (E := E) hCclosed hCconv hC0, ?_⟩
    classical
    dsimp
    refine ⟨?_, ?_⟩
    ·
      simpa using
        (minkowskiGauge_eq_conjugate_indicator_polar (E := E) (C := C) hCclosed hCconv hC0)
    · simpa using (minkowskiGauge_polar_eq_conjugate_indicator (E := E) (C := C) hC0)

end

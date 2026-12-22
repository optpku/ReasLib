/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Gauge.Polar
public import ReasLib.Analysis.Convex.SupportFunction.Coordinate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polar gauges, support functions, and polar sets

The polar gauge of an extended-real gauge is the coordinate support
function of its unit sublevel. Consequently, the unit sublevel of the
polar gauge is the unit polar of the original unit sublevel.

For a nonempty set whose nonnegative dilates cover the space, its
coordinate support equals the polar of its real Minkowski gauge.
The module also relates mutual polarity of sets to mutual polarity
of their real gauges under the stated closedness, convexity, and
covering hypotheses.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 15.
-/

public section

open scoped Matrix Pointwise

/-- The coordinate support of any set is bounded above by the polar of its
real gauge, viewed as an extended-real function. -/
theorem SupportFunction.coordinate_le_polarGauge_gauge {n : ℕ} (C : Set (Fin n → ℝ))
    (xStar : Fin n → ℝ) :
    coordinate C xStar ≤ polarGauge (fun x => (gauge C x : EReal)) xStar := by
  rw [coordinate_apply]
  refine le_sInf fun μ hμ => sSup_le ?_
  rintro _ ⟨y, hy, rfl⟩
  have hg : (gauge C y : EReal) ≤ 1 := by
    exact_mod_cast gauge_le_one_of_mem hy
  exact (hμ.2 y).trans (by simpa using mul_le_mul_of_nonneg_left hg hμ.1)

/-- If a nonempty set's nonnegative dilates cover the coordinate space, the
polar of its coerced real gauge is bounded above by its coordinate support. -/
lemma polarGauge_gauge_le_coordinateSupport {n : ℕ} {C : Set (Fin n → ℝ)}
    (hCne : C.Nonempty)
    (hCabs : ∀ x : Fin n → ℝ, ∃ r : ℝ, 0 ≤ r ∧ ∃ y ∈ C, x = r • y) :
    ∀ xStar : Fin n → ℝ,
      polarGauge (fun x => (gauge C x : EReal)) xStar ≤ SupportFunction.coordinate C xStar := by
  intro xStar
  by_cases htop : SupportFunction.coordinate C xStar = ⊤
  · simp [htop]
  have hnonneg :
      (0 : EReal) ≤ SupportFunction.coordinate C xStar :=
    SupportFunction.coordinate_nonneg_of_nonneg_smul_cover (C := C) hCne hCabs xStar
  have hbot : SupportFunction.coordinate C xStar ≠ ⊥ := by
    intro hbot
    have hle : (0 : EReal) ≤ (⊥ : EReal) := by
      calc
        (0 : EReal) ≤ SupportFunction.coordinate C xStar := hnonneg
        _ = (⊥ : EReal) := hbot
    have hlt : (⊥ : EReal) < (0 : EReal) := by
      simp
    exact (not_le_of_gt hlt) hle
  set μ : ℝ := (SupportFunction.coordinate C xStar).toReal
  have hμE : SupportFunction.coordinate C xStar = (μ : EReal) := by
    simpa [μ] using
      (EReal.coe_toReal (x := SupportFunction.coordinate C xStar) htop hbot).symm
  have hμ_nonneg : 0 ≤ μ := by
    have hnonneg' := hnonneg
    rw [hμE] at hnonneg'
    exact (EReal.coe_le_coe_iff).1 hnonneg'
  have hμmem :
      0 ≤ (μ : EReal) ∧
        ∀ x : Fin n → ℝ,
          ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ (μ : EReal) * (gauge C x : EReal) := by
    refine ⟨?_, ?_⟩
    · exact_mod_cast hμ_nonneg
    · intro x
      have hreal : dotProduct x xStar ≤ μ * gauge C x := by
        refine le_of_forall_pos_le_add ?_
        intro ε hε
        have hμ1_pos : 0 < μ + 1 := by linarith
        set δ : ℝ := ε / (μ + 1)
        have hδpos : 0 < δ := by
          dsimp [δ]
          exact div_pos hε hμ1_pos
        have hlt : gauge C x < gauge C x + δ := by linarith
        have hlt' :
            sInf {r : ℝ | 0 ≤ r ∧ ∃ y ∈ C, x = r • y} < gauge C x + δ := by
          simpa only [← gauge_eq_sInf_nonneg C x] using hlt
        have hS_nonempty : Set.Nonempty {r : ℝ | 0 ≤ r ∧ ∃ y ∈ C, x = r • y} := by
          rcases hCabs x with ⟨r, hr0, y, hyC, hxy⟩
          exact ⟨r, hr0, y, hyC, hxy⟩
        obtain ⟨r, hrS, hrlt⟩ := exists_lt_of_csInf_lt hS_nonempty hlt'
        rcases hrS with ⟨hr0, y, hyC, hxy⟩
        have hdot : dotProduct x xStar = r * dotProduct y xStar := by
          calc
            dotProduct x xStar = dotProduct (r • y) xStar := by simp [hxy]
            _ = dotProduct xStar (r • y) := by simp [dotProduct_comm]
            _ = r * dotProduct xStar y := by
                  simp [dotProduct_smul, smul_eq_mul]
            _ = r * dotProduct y xStar := by simp [dotProduct_comm]
        have hsup : dotProduct y xStar ≤ μ :=
          (SupportFunction.coordinate_le_coe_iff C xStar μ).1 hμE.le y hyC
        have hle1 : r * dotProduct y xStar ≤ r * μ :=
          mul_le_mul_of_nonneg_left hsup hr0
        have hle_r : r ≤ gauge C x + δ := le_of_lt hrlt
        have hle2 : r * μ ≤ (gauge C x + δ) * μ :=
          mul_le_mul_of_nonneg_right hle_r hμ_nonneg
        have hle' : dotProduct x xStar ≤ (gauge C x + δ) * μ := by
          calc
            dotProduct x xStar = r * dotProduct y xStar := hdot
            _ ≤ r * μ := hle1
            _ ≤ (gauge C x + δ) * μ := hle2
        have hδ_nonneg : 0 ≤ δ := le_of_lt hδpos
        have hμ_le : μ ≤ μ + 1 := by linarith
        have hmul_le : μ * δ ≤ (μ + 1) * δ :=
          mul_le_mul_of_nonneg_right hμ_le hδ_nonneg
        have hμ1_ne : μ + 1 ≠ 0 := ne_of_gt hμ1_pos
        have hmul_eq : (μ + 1) * δ = ε := by
          dsimp [δ]
          field_simp [hμ1_ne]
        have hμδ_le : μ * δ ≤ ε := by
          simpa [hmul_eq] using hmul_le
        have hle'' : dotProduct x xStar ≤ μ * gauge C x + ε := by
          calc
            dotProduct x xStar ≤ (gauge C x + δ) * μ := hle'
            _ = μ * gauge C x + μ * δ := by ring
            _ ≤ μ * gauge C x + ε := by
                  have h' := add_le_add_left hμδ_le (μ * gauge C x)
                  simpa [add_comm, add_left_comm, add_assoc] using h'
        exact hle''
      have hE :
          ((dotProduct x xStar : ℝ) : EReal) ≤ ((μ * gauge C x : ℝ) : EReal) := by
        exact_mod_cast hreal
      have hmulE :
          ((μ * gauge C x : ℝ) : EReal) =
            (μ : EReal) * (gauge C x : EReal) := by
        simp [EReal.coe_mul]
      simpa [hmulE] using hE
  have hle :
      polarGauge (fun x => (gauge C x : EReal)) xStar ≤ (μ : EReal) := by
    exact polarGauge_le_of_feasible hμmem
  simpa [hμE] using hle

/-- The polar of the coerced real gauge of a nonempty set equals its coordinate support
if its nonnegative dilates cover the space. -/
theorem polarGauge.gauge_eq_coordinateSupport {n : ℕ} {C : Set (Fin n → ℝ)}
    (hCne : C.Nonempty)
    (hCabs : ∀ x : Fin n → ℝ, ∃ r : ℝ, 0 ≤ r ∧ ∃ y ∈ C, x = r • y) :
    polarGauge (fun x => (gauge C x : EReal)) = SupportFunction.coordinate C := by
  funext xStar
  exact le_antisymm (polarGauge_gauge_le_coordinateSupport hCne hCabs xStar)
    (SupportFunction.coordinate_le_polarGauge_gauge C xStar)

/-- Coordinate support of a set is bounded above by the coerced real gauge of its
unit polar when the polar's nonnegative dilates cover the space. -/
theorem SupportFunction.coordinate_le_gauge_of_polarSet {n : ℕ} {C D : Set (Fin n → ℝ)}
    (hDabs : ∀ x : Fin n → ℝ, ∃ lam : ℝ, 0 ≤ lam ∧ x ∈ (fun y => lam • y) '' D)
    (hD : D = {xStar | ∀ x ∈ C, (x ⬝ᵥ xStar : ℝ) ≤ 1}) :
    ∀ xStar : Fin n → ℝ,
      SupportFunction.coordinate C xStar ≤ (gauge D xStar : EReal) := by
  intro xStar
  apply (SupportFunction.coordinate_le_coe_iff C xStar (gauge D xStar)).2
  intro x hx
  rw [gauge_eq_sInf_nonneg]
  apply le_csInf
  · obtain ⟨r, hr, y, hy, hxy⟩ := hDabs xStar
    exact ⟨r, hr, y, hy, hxy.symm⟩
  · rintro r ⟨hr, y, hy, hxy⟩
    have hpolar : ∀ z ∈ C, dotProduct z y ≤ 1 := by
      rwa [hD] at hy
    have hdot : dotProduct x xStar = r * dotProduct x y := by
      simp [hxy, dotProduct_smul, smul_eq_mul]
    rw [hdot]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hpolar x hx) hr

/-- Coordinate support of a set containing zero equals the coerced real gauge of
its unit polar when the nonnegative dilates of each set cover the space. -/
theorem SupportFunction.coordinate_eq_gauge_of_polarSet {n : ℕ} {C D : Set (Fin n → ℝ)}
    (hC0 : (0 : Fin n → ℝ) ∈ C)
    (hCabs : ∀ x : Fin n → ℝ, ∃ lam : ℝ, 0 ≤ lam ∧ x ∈ (fun y => lam • y) '' C)
    (hDabs : ∀ x : Fin n → ℝ, ∃ lam : ℝ, 0 ≤ lam ∧ x ∈ (fun y => lam • y) '' D)
    (hD : D = {xStar | ∀ x ∈ C, (x ⬝ᵥ xStar : ℝ) ≤ 1}) :
    SupportFunction.coordinate C = fun xStar => (gauge D xStar : EReal) := by
  have hD_sublevel : D = {xStar | SupportFunction.coordinate C xStar ≤ (1 : EReal)} :=
    hD.trans SupportFunction.coordinate_sublevel_one_eq_polarSet.symm
  have hcover : ∀ x : Fin n → ℝ, ∃ r : ℝ, 0 ≤ r ∧ ∃ y ∈ C, x = r • y := by
    intro x
    obtain ⟨r, hr, y, hy, hxy⟩ := hCabs x
    exact ⟨r, hr, y, hy, hxy.symm⟩
  have hk : IsGauge (SupportFunction.coordinate C) := by
    rw [← polarGauge.gauge_eq_coordinateSupport ⟨0, hC0⟩ hcover]
    exact polarGauge_isGauge _
  have hfinite : ∀ x, SupportFunction.coordinate C x ≠ ⊤ := by
    intro x htop
    have hle := SupportFunction.coordinate_le_gauge_of_polarSet hDabs hD x
    rw [htop] at hle
    exact EReal.coe_ne_top _ (top_le_iff.mp hle)
  rw [hD_sublevel]
  exact (hk.gauge_sublevel_one_eq hfinite).symm

/-- Two closed convex sets containing zero whose nonnegative dilates cover the space
are unit polars of one another exactly when their coerced real gauges are polar to one another. -/
theorem mutual_polarSets_iff_mutual_polarGauges {n : ℕ} {C D : Set (Fin n → ℝ)}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hC0 : (0 : Fin n → ℝ) ∈ C)
    (hCabs : ∀ x : Fin n → ℝ, ∃ lam : ℝ, 0 ≤ lam ∧ x ∈ (fun y => lam • y) '' C)
    (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) (hD0 : (0 : Fin n → ℝ) ∈ D)
    (hDabs : ∀ x : Fin n → ℝ, ∃ lam : ℝ, 0 ≤ lam ∧ x ∈ (fun y => lam • y) '' D) :
    (D = {xStar | ∀ x ∈ C, (x ⬝ᵥ xStar : ℝ) ≤ 1} ∧
        C = {x | ∀ xStar ∈ D, (x ⬝ᵥ xStar : ℝ) ≤ 1}) ↔
      (polarGauge (fun x => (gauge C x : EReal)) =
          (fun xStar => (gauge D xStar : EReal)) ∧
        polarGauge (fun xStar => (gauge D xStar : EReal)) =
          (fun x => (gauge C x : EReal))) := by
  have hcover (S : Set (Fin n → ℝ))
      (hS : ∀ x : Fin n → ℝ, ∃ r : ℝ, 0 ≤ r ∧ x ∈ (fun y => r • y) '' S) :
      ∀ x : Fin n → ℝ, ∃ r : ℝ, 0 ≤ r ∧ ∃ y ∈ S, x = r • y := by
    intro x
    obtain ⟨r, hr, y, hy, hxy⟩ := hS x
    exact ⟨r, hr, y, hy, hxy.symm⟩
  rw [polarGauge.gauge_eq_coordinateSupport ⟨0, hC0⟩ (hcover C hCabs),
    polarGauge.gauge_eq_coordinateSupport ⟨0, hD0⟩ (hcover D hDabs)]
  constructor
  · rintro ⟨hD, hC⟩
    exact ⟨SupportFunction.coordinate_eq_gauge_of_polarSet hC0 hCabs hDabs hD,
      SupportFunction.coordinate_eq_gauge_of_polarSet hD0 hDabs hCabs
        (by simpa only [dotProduct_comm] using hC)⟩
  · rintro ⟨hCD, hDC⟩
    have hDset := eq_sublevel_one_of_gauge_eq hD_closed hD_conv hD0 hDabs hCD.symm
    have hCset := eq_sublevel_one_of_gauge_eq hC_closed hC_conv hC0 hCabs hDC.symm
    refine ⟨hDset.trans SupportFunction.coordinate_sublevel_one_eq_polarSet, ?_⟩
    simpa only [dotProduct_comm] using
      hCset.trans (SupportFunction.coordinate_sublevel_one_eq_polarSet (C := D))

/-- The coordinate support of the unit sublevel of an extended-real function is bounded
by its polar gauge. -/
lemma SupportFunction.coordinate_unitSublevel_le_polarGauge {n : ℕ} {k : (Fin n → ℝ) → EReal}
    (xStar : Fin n → ℝ) :
    SupportFunction.coordinate {x | k x ≤ (1 : EReal)} xStar ≤ polarGauge k xStar := by
  unfold polarGauge
  refine le_sInf ?_
  intro μ hμ
  rcases hμ with ⟨hμ0, hμ⟩
  rw [SupportFunction.coordinate_apply]
  refine sSup_le ?_
  intro z hz
  rcases hz with ⟨x, hx, rfl⟩
  have hxk : k x ≤ (1 : EReal) := by simpa using hx
  have hdot : ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ μ * k x := hμ x
  have hmul : μ * k x ≤ μ := by
    have hmul' : μ * k x ≤ μ * (1 : EReal) :=
      mul_le_mul_of_nonneg_left hxk hμ0
    simpa using hmul'
  exact hdot.trans hmul

/-- If the unit-sublevel support function is finite, then any `x` with `k x = 0` pairs
nonpositively with the dual vector. -/
lemma IsGauge.dotProduct_le_zero_of_eq_zero_of_coordinate_ne_top {n : ℕ}
    {k : (Fin n → ℝ) → EReal} (hk : IsGauge k) {xStar : Fin n → ℝ}
    (hμtop : SupportFunction.coordinate {x | k x ≤ (1 : EReal)} xStar ≠ ⊤)
    {x : Fin n → ℝ} (hx0 : k x = 0) :
    ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ 0 := by
  set C : Set (Fin n → ℝ) := {x | k x ≤ (1 : EReal)}
  set μ : EReal := SupportFunction.coordinate C xStar
  have hC0 : (0 : Fin n → ℝ) ∈ C := by
    have hk0 : k 0 = 0 := hk.2.2.2
    have : k 0 ≤ (1 : EReal) := by simp [hk0]
    simpa [C] using this
  have hμ_nonneg : (0 : EReal) ≤ μ :=
    SupportFunction.coordinate_nonneg_of_zero_mem (C := C) hC0 xStar
  have hμtop' : μ ≠ ⊤ := by simpa [μ, C] using hμtop
  have hμ_le_real : μ ≤ (μ.toReal : EReal) := EReal.le_coe_toReal (x := μ) hμtop'
  have hdot_le_mu : ∀ y ∈ C, ((y ⬝ᵥ xStar : ℝ) : EReal) ≤ μ := by
    intro y hy
    exact SupportFunction.coe_dotProduct_le_coordinate hy
  by_contra hpos
  have hpos' : (0 : EReal) < ((x ⬝ᵥ xStar : ℝ) : EReal) := lt_of_not_ge hpos
  have hpos_real : 0 < (x ⬝ᵥ xStar : ℝ) := (EReal.coe_lt_coe_iff).1 hpos'
  set t : ℝ := μ.toReal / (x ⬝ᵥ xStar : ℝ) + 1
  have hμ_real_nonneg : 0 ≤ μ.toReal := EReal.toReal_nonneg hμ_nonneg
  have htpos : 0 < t := by
    have hfrac_nonneg : 0 ≤ μ.toReal / (x ⬝ᵥ xStar : ℝ) :=
      div_nonneg hμ_real_nonneg (le_of_lt hpos_real)
    have : 0 < μ.toReal / (x ⬝ᵥ xStar : ℝ) + 1 := by linarith
    simpa [t] using this
  have hxC : t • x ∈ C := by
    have hhom : k (t • x) = ((t : ℝ) : EReal) * k x :=
      hk.2.2.1 x t (le_of_lt htpos)
    have hzero : k (t • x) = 0 := by simpa [hx0] using hhom
    have hle : k (t • x) ≤ (1 : EReal) := by simp [hzero]
    simpa [C] using hle
  have hdot_le : ((dotProduct (t • x) xStar : ℝ) : EReal) ≤ μ := hdot_le_mu _ hxC
  have hdot_gt_real : μ.toReal < t * (x ⬝ᵥ xStar : ℝ) := by
    have hd_ne : (x ⬝ᵥ xStar : ℝ) ≠ 0 := ne_of_gt hpos_real
    have hmul :
        t * (x ⬝ᵥ xStar : ℝ) = μ.toReal + (x ⬝ᵥ xStar : ℝ) := by
      dsimp [t]
      field_simp [hd_ne]
    have : μ.toReal < μ.toReal + (x ⬝ᵥ xStar : ℝ) := by linarith [hpos_real]
    simpa [hmul] using this
  have hdot_gt : (μ.toReal : EReal) < ((dotProduct (t • x) xStar : ℝ) : EReal) := by
    have hdot_eq : dotProduct (t • x) xStar = t * (x ⬝ᵥ xStar : ℝ) := by
      simp [smul_dotProduct]
    have : (μ.toReal : EReal) < (t * (x ⬝ᵥ xStar : ℝ) : EReal) :=
      (EReal.coe_lt_coe_iff).2 hdot_gt_real
    simpa [hdot_eq] using this
  have hμ_lt : μ < ((dotProduct (t • x) xStar : ℝ) : EReal) :=
    lt_of_le_of_lt hμ_le_real hdot_gt
  exact (not_lt_of_ge hdot_le) hμ_lt

/-- For a gauge, its polar is bounded above by the coordinate support of its unit sublevel. -/
lemma polarGauge.le_coordinate_unitSublevel {n : ℕ} {k : (Fin n → ℝ) → EReal}
    (hk : IsGauge k) (xStar : Fin n → ℝ) :
    polarGauge k xStar ≤ SupportFunction.coordinate {x | k x ≤ (1 : EReal)} xStar := by
  classical
  set C : Set (Fin n → ℝ) := {x | k x ≤ (1 : EReal)}
  set μ : EReal := SupportFunction.coordinate C xStar
  by_cases hμtop : μ = ⊤
  · simp [μ, hμtop]
  · have hC0 : (0 : Fin n → ℝ) ∈ C := by
      have hk0 : k 0 = 0 := hk.2.2.2
      have : k 0 ≤ (1 : EReal) := by simp [hk0]
      simpa [C] using this
    have hμ_nonneg : (0 : EReal) ≤ μ :=
      SupportFunction.coordinate_nonneg_of_zero_mem hC0 xStar
    have hdot_le_mu : ∀ y ∈ C, ((y ⬝ᵥ xStar : ℝ) : EReal) ≤ μ := by
      intro y hy
      exact SupportFunction.coe_dotProduct_le_coordinate hy
    have hdot_le_zero :
        ∀ x : Fin n → ℝ, k x = 0 → ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ 0 := by
      intro x hx0
      exact IsGauge.dotProduct_le_zero_of_eq_zero_of_coordinate_ne_top hk hμtop hx0
    by_cases hμ0 : μ = 0
    · have hfeasible_pos :
          ∀ r : ℝ, 0 < r →
            (0 : EReal) ≤ (r : EReal) ∧
              ∀ x : Fin n → ℝ, ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ (r : EReal) * k x := by
        intro r hr
        refine ⟨by exact_mod_cast (le_of_lt hr), ?_⟩
        intro x
        by_cases hkx_top : k x = ⊤
        · have : (r : EReal) * k x = ⊤ := by
            simpa [hkx_top] using (EReal.coe_mul_top_of_pos hr)
          simp [this]
        · by_cases hkx0 : k x = 0
          · have hdot0 : ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ 0 := hdot_le_zero x hkx0
            simpa [hkx0] using hdot0
          ·
            have hkx_ne_bot : k x ≠ (⊥ : EReal) := IsGauge.ne_bot hk x
            set t : ℝ := (k x).toReal
            have hkx_eq : (t : EReal) = k x := by
              simpa [t] using (EReal.coe_toReal (x := k x) hkx_top hkx_ne_bot)
            have hkx_pos : (0 : EReal) < k x :=
              lt_of_le_of_ne (hk.2.1 x) (Ne.symm hkx0)
            have htpos : 0 < t := by
              have : (0 : EReal) < (t : EReal) := by simpa [hkx_eq] using hkx_pos
              exact (EReal.coe_pos).1 this
            set y : Fin n → ℝ := (t⁻¹) • x
            have hyC : y ∈ C := by
              have hhom : k y = ((t⁻¹ : ℝ) : EReal) * k x :=
                hk.2.2.1 x t⁻¹ (le_of_lt (inv_pos.mpr htpos))
              have hmul :
                  ((t⁻¹ : ℝ) : EReal) * k x = (1 : EReal) := by
                have htne : t ≠ 0 := ne_of_gt htpos
                calc
                  ((t⁻¹ : ℝ) : EReal) * k x =
                  ((t⁻¹ : ℝ) : EReal) * (t : EReal) := by simp [hkx_eq]
                  _ = ((t⁻¹ * t : ℝ) : EReal) := by
                      simp [EReal.coe_mul]
                  _ = (1 : EReal) := by
                      have : (t⁻¹ * t : ℝ) = 1 := by field_simp [htne]
                      simp [this]
              have hle : k y ≤ (1 : EReal) := by simp [hhom, hmul]
              simpa [C, y] using hle
            have hdot_le0 : ((y ⬝ᵥ xStar : ℝ) : EReal) ≤ μ := hdot_le_mu y hyC
            have hdot_le0' : ((y ⬝ᵥ xStar : ℝ) : EReal) ≤ 0 := by
              simpa [hμ0] using hdot_le0
            have hnonneg_rhs : (0 : EReal) ≤ (r : EReal) * k x := by
              exact EReal.mul_nonneg (by exact_mod_cast (le_of_lt hr)) (hk.2.1 x)
            have hx_eq : x = t • y := by
              have htne : t ≠ 0 := ne_of_gt htpos
              simp [y, smul_smul, htne]
            have hdot_eq :
                ((x ⬝ᵥ xStar : ℝ) : EReal) =
                  (t : EReal) * ((y ⬝ᵥ xStar : ℝ) : EReal) := by
              have hdot_eq_real : (x ⬝ᵥ xStar : ℝ) = t * (y ⬝ᵥ xStar : ℝ) := by
                simp [hx_eq, smul_dotProduct]
              simp [hdot_eq_real, EReal.coe_mul]
            have hdot_le0x : ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ 0 := by
              have hmul :
                  (t : EReal) * ((y ⬝ᵥ xStar : ℝ) : EReal) ≤ (t : EReal) * (0 : EReal) := by
                have ht_nonneg : (0 : EReal) ≤ (t : EReal) := by exact_mod_cast (le_of_lt htpos)
                exact mul_le_mul_of_nonneg_left hdot_le0' ht_nonneg
              simpa [hdot_eq] using hmul
            exact le_trans hdot_le0x hnonneg_rhs
      have hle_pos :
          ∀ r : ℝ, 0 < r → polarGauge k xStar ≤ (r : EReal) := by
        intro r hr
        unfold polarGauge
        exact sInf_le (hfeasible_pos r hr)
      by_contra hpos
      have hpos' : (0 : EReal) < polarGauge k xStar :=
        lt_of_not_ge (by simpa [hμ0] using hpos)
      obtain ⟨r, hr0, hrlt⟩ := EReal.exists_between_coe_real hpos'
      have hr0' : 0 < r := (EReal.coe_pos).1 hr0
      have hle := hle_pos r hr0'
      exact (not_lt_of_ge hle) hrlt
    · have hμpos : (0 : EReal) < μ := lt_of_le_of_ne hμ_nonneg (Ne.symm hμ0)
      unfold polarGauge
      refine sInf_le ?_
      refine ⟨hμ_nonneg, ?_⟩
      intro x
      by_cases hkx_top : k x = ⊤
      · have : μ * k x = ⊤ := by
          simpa [hkx_top] using (EReal.mul_top_of_pos hμpos)
        simp [this]
      · by_cases hkx0 : k x = 0
        · have hdot0 : ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ 0 := hdot_le_zero x hkx0
          simpa [hkx0] using hdot0
        · have hkx_ne_bot : k x ≠ (⊥ : EReal) := IsGauge.ne_bot hk x
          set t : ℝ := (k x).toReal
          have hkx_eq : (t : EReal) = k x := by
            simpa [t] using (EReal.coe_toReal (x := k x) hkx_top hkx_ne_bot)
          have hkx_pos : (0 : EReal) < k x :=
            lt_of_le_of_ne (hk.2.1 x) (Ne.symm hkx0)
          have htpos : 0 < t := by
            have : (0 : EReal) < (t : EReal) := by simpa [hkx_eq] using hkx_pos
            exact (EReal.coe_pos).1 this
          set y : Fin n → ℝ := (t⁻¹) • x
          have hyC : y ∈ C := by
            have hhom : k y = ((t⁻¹ : ℝ) : EReal) * k x :=
              hk.2.2.1 x t⁻¹ (le_of_lt (inv_pos.mpr htpos))
            have hmul :
                ((t⁻¹ : ℝ) : EReal) * k x = (1 : EReal) := by
              have htne : t ≠ 0 := ne_of_gt htpos
              calc
                ((t⁻¹ : ℝ) : EReal) * k x =
                    ((t⁻¹ : ℝ) : EReal) * (t : EReal) := by simp [hkx_eq]
                _ = ((t⁻¹ * t : ℝ) : EReal) := by
                    simp [EReal.coe_mul]
                _ = (1 : EReal) := by
                    have : (t⁻¹ * t : ℝ) = 1 := by field_simp [htne]
                    simp [this]
            have hle : k y ≤ (1 : EReal) := by simp [hhom, hmul]
            simpa [C, y] using hle
          have hdot_le : ((y ⬝ᵥ xStar : ℝ) : EReal) ≤ μ := hdot_le_mu y hyC
          have hx_eq : x = t • y := by
            have htne : t ≠ 0 := ne_of_gt htpos
            simp [y, smul_smul, htne]
          have hdot_eq :
              ((x ⬝ᵥ xStar : ℝ) : EReal) =
                (t : EReal) * ((y ⬝ᵥ xStar : ℝ) : EReal) := by
            have hdot_eq_real : (x ⬝ᵥ xStar : ℝ) = t * (y ⬝ᵥ xStar : ℝ) := by
              simp [hx_eq, smul_dotProduct]
            simp [hdot_eq_real, EReal.coe_mul]
          have hmul :
              (t : EReal) * ((y ⬝ᵥ xStar : ℝ) : EReal) ≤ (t : EReal) * μ := by
            have ht_nonneg : (0 : EReal) ≤ (t : EReal) := by exact_mod_cast (le_of_lt htpos)
            exact mul_le_mul_of_nonneg_left hdot_le ht_nonneg
          have hmul' :
              (t : EReal) * μ = μ * k x := by
            simp [hkx_eq, EReal.mul_comm]
          simpa [hdot_eq, hmul'] using hmul

/-- The support function of a gauge's unit sublevel equals the polar gauge. -/
lemma SupportFunction.coordinate_unitSublevel_eq_polarGauge {n : ℕ} {k : (Fin n → ℝ) → EReal}
    (hk : IsGauge k) (xStar : Fin n → ℝ) :
    SupportFunction.coordinate {x | k x ≤ (1 : EReal)} xStar = polarGauge k xStar := by
  exact le_antisymm
    (SupportFunction.coordinate_unitSublevel_le_polarGauge xStar)
    (polarGauge.le_coordinate_unitSublevel hk xStar)

/-- The unit sublevel of the polar gauge is the polar set of the original
gauge's unit sublevel under the coordinate dot product. -/
theorem unitSublevel_polarGauge_eq_polarSet {n : ℕ} {k : (Fin n → ℝ) → EReal} (hk : IsGauge k) :
    let C : Set (Fin n → ℝ) := {x | k x ≤ (1 : EReal)}
    {xStar | polarGauge k xStar ≤ (1 : EReal)} =
      {xStar | ∀ x ∈ C, (x ⬝ᵥ xStar : ℝ) ≤ 1} := by
  intro C
  calc
    {xStar | polarGauge k xStar ≤ (1 : EReal)} =
        {xStar | SupportFunction.coordinate C xStar ≤ (1 : EReal)} := by
      ext xStar
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
        SupportFunction.coordinate_unitSublevel_eq_polarGauge hk xStar]
    _ = {xStar | ∀ x ∈ C, (x ⬝ᵥ xStar : ℝ) ≤ 1} :=
      SupportFunction.coordinate_sublevel_one_eq_polarSet

module

public import Mathlib.Analysis.Convex.EGauge
public import Mathlib.Analysis.Convex.Gauge
public import ReasLib.Analysis.Convex.WithTopFunction

@[expose] public section

open scoped Pointwise

/-- The real gauge of `C` at `x` is the infimum of the nonnegative scales for
which a scaled vector of `C` equals `x`. -/
theorem gauge_eq_sInf_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : Set E) (x : E) :
    gauge C x = sInf {r : ℝ | 0 ≤ r ∧ ∃ y ∈ C, x = r • y} := by
  by_cases hx : x = 0
  · subst x
    rw [gauge_zero]
    by_cases hzero : (0 : E) ∈ C
    · have hscales : {r : ℝ | 0 ≤ r ∧ ∃ y ∈ C, (0 : E) = r • y} = Set.Ici 0 := by
        ext r
        exact ⟨fun hr => hr.1, fun hr => ⟨hr, 0, hzero, (smul_zero r).symm⟩⟩
      rw [hscales, isLeast_Ici.csInf_eq]
    · by_cases hC : C.Nonempty
      · obtain ⟨y, hy⟩ := hC
        have hscales : {r : ℝ | 0 ≤ r ∧ ∃ z ∈ C, (0 : E) = r • z} = {0} := by
          ext r
          constructor
          · rintro ⟨_, z, hz, heq⟩
            exact Set.mem_singleton_iff.mpr
              ((smul_eq_zero.mp heq.symm).resolve_right fun hz0 => hzero (hz0 ▸ hz))
          · intro hr
            rcases Set.mem_singleton_iff.mp hr with rfl
            exact ⟨le_rfl, y, hy, (zero_smul ℝ y).symm⟩
        rw [hscales, csInf_singleton]
      · rw [Set.not_nonempty_iff_eq_empty.mp hC]
        simp [Real.sInf_empty]
  · rw [gauge_def]
    congr 1
    ext r
    change (0 < r ∧ x ∈ r • C) ↔ (0 ≤ r ∧ ∃ y ∈ C, x = r • y)
    constructor
    · rintro ⟨hr, hmem⟩
      obtain ⟨y, hy, heq⟩ := Set.mem_smul_set.mp hmem
      exact ⟨hr.le, y, hy, heq.symm⟩
    · rintro ⟨hr, y, hy, heq⟩
      refine ⟨lt_of_le_of_ne hr ?_, Set.mem_smul_set.mpr ⟨y, hy, heq.symm⟩⟩
      intro hr0
      exact hx (heq.trans (hr0 ▸ zero_smul ℝ y))

variable {p : ℕ}

/-- If a set in `Fin p → ℝ` contains the origin in its interior, every point is
contained in a positive scalar multiple of the set. -/
theorem exists_pos_smul_mem_of_zero_mem_interior
    {K : Set (Fin p → ℝ)} (hK_zero : (0 : Fin p → ℝ) ∈ interior K) (r : Fin p → ℝ) :
    ∃ t : ℝ, 0 < t ∧ r ∈ t • K := by
  have hK_nhds : K ∈ nhds (0 : Fin p → ℝ) := mem_interior_iff_mem_nhds.1 hK_zero
  have hK_abs : Absorbent ℝ K := absorbent_nhds_zero hK_nhds
  have hK_nonempty : {t : ℝ | 0 < t ∧ r ∈ t • K}.Nonempty := hK_abs.gauge_set_nonempty
  simpa [Set.nonempty_def] using hK_nonempty

/-- For a convex set containing the origin in its interior, its gauge is less
than one exactly at the points of the set's interior. -/
theorem gauge_lt_one_iff_mem_interior_of_convex_of_zero_mem_interior
    {K : Set (Fin p → ℝ)} (hK_convex : Convex ℝ K)
    (hK_zero : (0 : Fin p → ℝ) ∈ interior K) {r : Fin p → ℝ} :
    gauge K r < 1 ↔ r ∈ interior K := by
  have hK_nhds : K ∈ nhds (0 : Fin p → ℝ) := mem_interior_iff_mem_nhds.1 hK_zero
  rw [gauge_lt_one_iff_mem_interior hK_convex hK_nhds]

/-- For a closed convex set containing the origin in its interior, its gauge is
at most one exactly at the points of the set. -/
theorem gauge_le_one_iff_mem_of_isClosed_of_convex_of_zero_mem_interior
    {K : Set (Fin p → ℝ)} (hK_closed : IsClosed K) (hK_convex : Convex ℝ K)
    (hK_zero : (0 : Fin p → ℝ) ∈ interior K) {r : Fin p → ℝ} :
    gauge K r ≤ 1 ↔ r ∈ K := by
  have hK_nhds : K ∈ nhds (0 : Fin p → ℝ) := mem_interior_iff_mem_nhds.1 hK_zero
  rw [gauge_le_one_iff_mem_closure hK_convex hK_nhds, hK_closed.closure_eq]

noncomputable section

open scoped Topology ENNReal NNReal WithTopConvexAnalysis

universe u

/-- The `WithTop ℝ`-valued Minkowski functional reads the finite values of `egauge ℝ≥0 Q` as real
numbers and takes the value `⊤` when no nonnegative scaling of `Q` contains the point. -/
abbrev minkowskiFunctional {F : Type u} [SMul ℝ F] (Q : Set F) : F → WithTop ℝ :=
  fun x ↦
    if egauge ℝ≥0 Q x = ⊤ then ⊤ else ((egauge ℝ≥0 Q x).toReal : WithTop ℝ)

namespace MinkowskiFunctional

scoped notation:max "ψ[" Q "]" => minkowskiFunctional Q

end MinkowskiFunctional

open scoped MinkowskiFunctional

section GaugeBridge

variable {F : Type u}
variable [AddCommGroup F] [Module ℝ F]

/-- On the effective domain `dom (ψ[Q])`, the Minkowski functional agrees with the real-valued
gauge, coerced to `WithTop ℝ`. -/
theorem minkowskiFunctional_eq_gauge
    {Q : Set F} {x : F} (hx : x ∈ dom (ψ[Q])) :
    ψ[Q] x = (gauge Q x : WithTop ℝ) := by
  -- Read the finite `WithTop` value as a real number before comparing with the canonical gauge.
  let e : ℝ≥0∞ := egauge ℝ≥0 Q x
  have he_ne_top : e ≠ ⊤ := by
    intro he_top
    have : ψ[Q] x = ⊤ := by
      simp [minkowskiFunctional, e, he_top]
    exact (ne_of_lt hx) this
  have hrealpart : withTopRealPart (ψ[Q]) x = e.toReal := by
    apply WithTop.coe_injective
    rw [coe_withTopRealPart hx]
    simp [minkowskiFunctional, e, he_ne_top]
  have hreal_eq_gauge : e.toReal = gauge Q x := by
    by_cases hs : {r : ℝ | 0 < r ∧ x ∈ r • Q}.Nonempty
    · have hlower : e.toReal ≤ gauge Q x := by
        -- Every positive scale witnessing membership bounds the extended gauge from above.
        have hs' : {r ∈ Set.Ioi (0 : ℝ) | x ∈ r • Q}.Nonempty := by
          rcases hs with ⟨r, hr, hxr⟩
          exact ⟨r, hr, hxr⟩
        rw [gauge_def]
        refine le_csInf hs' ?_
        intro r hr
        let c : ℝ≥0 := ⟨r, le_of_lt hr.1⟩
        have he_le : e ≤ (c : ℝ≥0∞) := by
          have hc_mem : x ∈ c • Q := by
            exact hr.2
          exact egauge_le_of_mem_smul (𝕜 := ℝ≥0) (c := c) hc_mem
        have htoReal : e.toReal ≤ r := by
          exact ENNReal.toReal_mono ENNReal.coe_ne_top he_le
        exact htoReal
      have hupper : gauge Q x ≤ e.toReal := by
        -- Approximate the infimum defining `egauge` by an actual scaling witness.
        refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        let r : ℝ≥0 := ⟨e.toReal + ε, add_nonneg ENNReal.toReal_nonneg hε.le⟩
        have he_lt : e < (r : ℝ≥0∞) := by
          have htoReal_lt : e.toReal < (r : ℝ) := by
            change e.toReal < e.toReal + ε
            exact lt_add_of_pos_right e.toReal hε
          exact (ENNReal.toReal_lt_toReal he_ne_top ENNReal.coe_ne_top).1 htoReal_lt
        rcases egauge_lt_iff.1 he_lt with ⟨c, hxc, hc_lt⟩
        have hc_real : (c : ℝ) < e.toReal + ε := by
          exact NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hc_lt)
        exact (gauge_le_of_mem c.2 hxc).trans_lt hc_real
      exact le_antisymm hlower hupper
    · have hgauge_zero : gauge Q x = 0 := by
        -- If no positive scaling contains `x`, then the gauge infimum is taken over the empty set.
        have hempty : {r ∈ Set.Ioi (0 : ℝ) | x ∈ r • Q} = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.2
          intro r hr
          exact hs ⟨r, hr.1, hr.2⟩
        rw [gauge_def, hempty, Real.sInf_empty]
      have hx_zero : x ∈ (0 : ℝ≥0) • Q := by
        by_contra hx_zero
        have he_top : e = ⊤ := by
          simpa [e] using
            (egauge_eq_top (𝕜 := ℝ≥0) (s := Q) (x := x)).2 fun c ↦ by
              rcases eq_or_lt_of_le c.2 with hc0 | hc
              · have hc0' : c = 0 := NNReal.eq (by simpa using hc0.symm)
                subst hc0'
                simpa using hx_zero
              · intro hxc
                exact hs ⟨(c : ℝ), hc, hxc⟩
        exact he_ne_top he_top
      have he_zero : e = 0 := by
        have he_le_zero : e ≤ 0 := by
          have h0 : egauge ℝ≥0 Q x ≤ ‖(0 : ℝ≥0)‖ₑ :=
            egauge_le_of_mem_smul (𝕜 := ℝ≥0) (c := (0 : ℝ≥0)) hx_zero
          have hnorm_zero : ‖(0 : ℝ≥0)‖ₑ = (0 : ℝ≥0∞) := by
            rfl
          rw [hnorm_zero] at h0
          simpa [e] using h0
        exact le_antisymm he_le_zero bot_le
      simp [he_zero, hgauge_zero]
  -- Coercing the finite real part back to `WithTop ℝ` gives the desired source-to-canonical bridge.
  calc
    ψ[Q] x = ((withTopRealPart (ψ[Q]) x : ℝ) : WithTop ℝ) := (coe_withTopRealPart hx).symm
    _ = (e.toReal : WithTop ℝ) := by rw [hrealpart]
    _ = (gauge Q x : WithTop ℝ) := by rw [hreal_eq_gauge]

end GaugeBridge

section

variable {E : Type u} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [ContinuousSMul ℝ E]

/-- If `0` lies in the interior of `Q`, then the Minkowski functional of `Q` is finite
everywhere. -/
theorem dom_minkowskiFunctional_eq_univ_of_zero_mem_interior
    {Q : Set E} (hQ_zero : (0 : E) ∈ interior Q) :
    dom (ψ[Q]) = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  -- Interior at the origin gives absorbency, so some positive scaling of `Q` contains `x`.
  have hQ_absorbent : Absorbent ℝ Q :=
    absorbent_nhds_zero (mem_interior_iff_mem_nhds.1 hQ_zero)
  obtain ⟨r, hr_pos, hxr⟩ := hQ_absorbent.gauge_set_nonempty (x := x)
  have he_ne_top : egauge ℝ≥0 Q x ≠ ⊤ := by
    intro he_top
    rw [egauge_eq_top] at he_top
    exact he_top ⟨r, hr_pos.le⟩ hxr
  -- Finite extended gauge means the `WithTop ℝ`-valued Minkowski functional is finite as well.
  simp [minkowskiFunctional, he_ne_top]

/-- If `0` lies in the interior of `Q`, then the Minkowski functional agrees everywhere with
the real-valued gauge, coerced to `WithTop ℝ`. -/
theorem minkowskiFunctional_eq_gauge_of_zero_mem_interior
    {Q : Set E} (hQ_zero : (0 : E) ∈ interior Q) (x : E) :
    ψ[Q] x = (gauge Q x : WithTop ℝ) := by
  have hx : x ∈ dom (ψ[Q]) := by
    rw [dom_minkowskiFunctional_eq_univ_of_zero_mem_interior hQ_zero]
    exact Set.mem_univ x
  exact minkowskiFunctional_eq_gauge hx

/-- The real-valued gauge of a convex set containing `0` in its interior is positively
homogeneous of degree one and convex on the whole space. -/
theorem gauge_posHom_and_convexOn_univ_of_convex_zero_mem_interior
    {Q : Set E} (hQ_convex : Convex ℝ Q) (hQ_zero : (0 : E) ∈ interior Q) :
    IsPositivelyHomogeneousOn 1 Set.univ (gauge Q) ∧
      ConvexOn ℝ Set.univ (gauge Q) := by
  have hQ_absorbent : Absorbent ℝ Q :=
    absorbent_nhds_zero (mem_interior_iff_mem_nhds.1 hQ_zero)
  constructor
  · refine {
      smul_mem := by
        intro x _ τ
        simp
      map_smul := by
        intro x _ τ
        rw [NNReal.smul_def, gauge_smul_of_nonneg (s := Q) (a := (τ : ℝ)) τ.2 x]
        have hτ : (τ : ℝ).rpow (1 : ℝ) = (τ : ℝ) := by
          exact Real.rpow_one (τ : ℝ)
        rw [hτ] }
    -- Positive homogeneity is exactly the canonical scaling law for the gauge.
  · refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb _
    -- Gauge subadditivity bounds the convex combination after scaling.
    calc
      gauge Q (a • x + b • y) ≤ gauge Q (a • x) + gauge Q (b • y) :=
        gauge_add_le hQ_convex hQ_absorbent _ _
      _ = a • gauge Q x + b • gauge Q y := by
        rw [gauge_smul_of_nonneg ha x, gauge_smul_of_nonneg hb y]

/-- If `Q` is convex and contains `0` in its interior, the everywhere-finite real
representative `withTopRealPart (ψ[Q])` of its Minkowski functional is positively homogeneous
of degree one and convex on the whole ambient real topological vector space. -/
theorem minkowskiFunctional_posHom_and_convexOn_univ_of_convex_zero_mem_interior
    {Q : Set E} (hQ_convex : Convex ℝ Q) (hQ_zero : (0 : E) ∈ interior Q) :
    IsPositivelyHomogeneousOn 1 Set.univ (withTopRealPart (ψ[Q])) ∧
      ConvexOn ℝ Set.univ (withTopRealPart (ψ[Q])) := by
  -- Transport the canonical gauge properties through the everywhere-finite pointwise equality.
  have hEq : withTopRealPart (ψ[Q]) = gauge Q := by
    funext x
    have hx : x ∈ dom (ψ[Q]) := by
      rw [dom_minkowskiFunctional_eq_univ_of_zero_mem_interior hQ_zero]
      exact Set.mem_univ x
    apply WithTop.coe_injective
    rw [coe_withTopRealPart hx, minkowskiFunctional_eq_gauge_of_zero_mem_interior hQ_zero]
  rw [hEq]
  exact gauge_posHom_and_convexOn_univ_of_convex_zero_mem_interior hQ_convex hQ_zero

end

end

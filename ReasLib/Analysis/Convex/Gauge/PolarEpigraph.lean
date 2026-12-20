/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Gauge.Polar
public import ReasLib.Analysis.Convex.Gauge.PolarSupport
public import ReasLib.Analysis.Convex.Gauge.Closed
import ReasLib.Analysis.Convex.InnerPolarCone.Bipolar
public import ReasLib.Analysis.Convex.Cone.InnerDual
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace
import ReasLib.Data.EReal.PositiveScaling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Epigraphs and bipolarity of gauges

The real-height epigraph of a polar gauge is obtained from the inner dual cone
of the original epigraph by negating the spatial coordinate. This makes the
polar a closed gauge. The double polar is recovered by taking the infimum of
heights in each fiber of the closed epigraph, so polarity is an involution on
closed gauges. The module also relates polar unit sublevels and identifies the
gauge and support function of a closed convex set containing zero as a polar pair
under the stated covering hypothesis.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 15.
-/

public section

open scoped BigOperators Pointwise RealInnerProductSpace Matrix

/-- A real-height point `(xStar, μ)` belongs to the epigraph of the polar of a gauge `k`
if and only if its transported image, with the Euclidean coordinate negated, lies in the
inner dual cone of the transported epigraph of `k`. -/
lemma polarGauge.mem_epigraph_iff_innerDual {n : ℕ} {k : (Fin n → ℝ) → EReal}
    (hk : IsGauge k) (xStar : Fin n → ℝ) (μ : ℝ) :
    ((xStar, μ) ∈ epigraph (S := (Set.univ : Set (Fin n → ℝ))) (polarGauge k)) ↔
      (let E₂ := EuclideanSpace ℝ (Fin n)
        let H₂ := WithLp 2 (E₂ × ℝ)
        let eH := eH_transport_to_H2 n
        let σ₂ : H₂ → H₂ := fun p => WithLp.toLp 2 (- (WithLp.ofLp p).1, (WithLp.ofLp p).2)
        let S₂ : Set H₂ := eH.symm '' epigraph (S := (Set.univ : Set (Fin n → ℝ))) k
        σ₂ (eH.symm (xStar, μ)) ∈
          (ProperCone.innerDual (E := H₂) S₂ : Set H₂)) := by
  classical
  let E₂ := EuclideanSpace ℝ (Fin n)
  let H₂ := WithLp 2 (E₂ × ℝ)
  let eH := eH_transport_to_H2 n
  let σ₂ : H₂ → H₂ := fun p => WithLp.toLp 2 (- (WithLp.ofLp p).1, (WithLp.ofLp p).2)
  let S₂ : Set H₂ := eH.symm '' epigraph (S := (Set.univ : Set (Fin n → ℝ))) k
  constructor
  · intro hmem
    have hμ : polarGauge k xStar ≤ (μ : EReal) :=
      (mem_epigraph_univ_iff (f := polarGauge k) (x := xStar) (μ := μ)).1 hmem
    refine
      (ProperCone.mem_innerDual (E := H₂) (s := S₂)
          (y := σ₂ (eH.symm (xStar, μ)))).2 ?_
    intro z hz
    rcases hz with ⟨p, hp, rfl⟩
    rcases p with ⟨x, r⟩
    have hx_le : k x ≤ (r : EReal) :=
      (mem_epigraph_univ_iff (f := k) (x := x) (μ := r)).1 hp
    have hr0 : 0 ≤ r := mem_epigraph_snd_nonneg_of_isGauge (k := k) hk hp
    have hEps : ∀ ε > 0, dotProduct x xStar ≤ (μ + ε) * r := by
      intro ε hε
      have hlt : polarGauge k xStar < ((μ + ε : ℝ) : EReal) := by
        have hltμ : (μ : EReal) < ((μ + ε : ℝ) : EReal) := by
          exact (EReal.coe_lt_coe_iff).2 (by linarith)
        exact lt_of_le_of_lt hμ hltμ
      obtain ⟨μ', hμ'mem, hμ'lt⟩ := (sInf_lt_iff).1 hlt
      have hineq1 : ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ μ' * k x := hμ'mem.2 x
      have hineq2 : μ' * k x ≤ μ' * (r : EReal) :=
        mul_le_mul_of_nonneg_left hx_le hμ'mem.1
      have hineq3 :
          μ' * (r : EReal) ≤ ((μ + ε : ℝ) : EReal) * (r : EReal) := by
        have hμ'le : μ' ≤ ((μ + ε : ℝ) : EReal) := le_of_lt hμ'lt
        exact mul_le_mul_of_nonneg_right hμ'le (by exact_mod_cast hr0)
      have hineq :
          ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ ((μ + ε : ℝ) : EReal) * (r : EReal) :=
        le_trans hineq1 (le_trans hineq2 hineq3)
      have hineq' :
          ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ ((μ + ε) * r : ℝ) := by
        simpa [EReal.coe_mul, mul_comm, mul_left_comm, mul_assoc] using hineq
      exact (EReal.coe_le_coe_iff).1 hineq'
    have hdot : dotProduct x xStar ≤ μ * r :=
      le_mul_of_forall_pos_add_mul hr0 hEps
    have hinner_nonneg : 0 ≤ - dotProduct x xStar + r * μ := by
      nlinarith [hdot]
    have hinner_eq :
        inner (𝕜 := ℝ) (eH.symm (x, r)) (σ₂ (eH.symm (xStar, μ))) =
          - dotProduct x xStar + r * μ := by
      dsimp [eH, σ₂]
      exact
        (inner_eH_symm_signflip (n := n) (x := x) (xStar := xStar) (r := r) (μ := μ))
    simpa [hinner_eq] using hinner_nonneg
  · intro hmem
    have hinner : ∀ x ∈ S₂, 0 ≤ inner (𝕜 := ℝ) x (σ₂ (eH.symm (xStar, μ))) :=
      (ProperCone.mem_innerDual (E := H₂) (s := S₂) (y := σ₂ (eH.symm (xStar, μ)))).1 hmem
    have hineq : ∀ {x : Fin n → ℝ} {r : ℝ},
        (x, r) ∈ epigraph (S := (Set.univ : Set (Fin n → ℝ))) k →
          dotProduct x xStar ≤ μ * r := by
      intro x r hx
      have hz : eH.symm (x, r) ∈ S₂ := by
        exact ⟨(x, r), hx, rfl⟩
      have hinner0 := hinner _ hz
      have hinner_eq :
          inner (𝕜 := ℝ) (eH.symm (x, r)) (σ₂ (eH.symm (xStar, μ))) =
            - dotProduct x xStar + r * μ := by
        dsimp [eH, σ₂]
        exact
          (inner_eH_symm_signflip (n := n) (x := x) (xStar := xStar) (r := r) (μ := μ))
      have hinner_nonneg : 0 ≤ - dotProduct x xStar + r * μ := by
        simpa [hinner_eq] using hinner0
      nlinarith [hinner_nonneg]
    have hμ0 : 0 ≤ μ := by
      have h0mem : ((0 : Fin n → ℝ), (1 : ℝ)) ∈
          epigraph (S := (Set.univ : Set (Fin n → ℝ))) k := by
        have h0le : k (0 : Fin n → ℝ) ≤ (1 : EReal) := by
          simp [hk.2.2.2]
        simpa [mem_epigraph_univ_iff] using h0le
      have h0 := hineq (x := 0) (r := (1 : ℝ)) h0mem
      simp at h0
      exact h0
    have hfeas :
        ∀ ε > 0,
          0 ≤ ((μ + ε : ℝ) : EReal) ∧
            ∀ x : Fin n → ℝ,
              ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ ((μ + ε : ℝ) : EReal) * k x := by
      intro ε hε
      refine ⟨?_, ?_⟩
      · exact_mod_cast (by linarith [hμ0, hε])
      · intro x
        by_cases hkx_top : k x = ⊤
        · have hpos : 0 < ((μ + ε : ℝ) : EReal) := by
            exact_mod_cast (by linarith [hμ0, hε])
          have hmul :
              ((μ + ε : ℝ) : EReal) * k x = ⊤ := by
            simpa [hkx_top] using (EReal.mul_top_of_pos (x := ((μ + ε : ℝ) : EReal)) hpos)
          have hle : ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ ((μ + ε : ℝ) : EReal) * k x := by
            rw [hmul]
            exact le_top
          exact hle
        · have hkx_bot : k x ≠ ⊥ := IsGauge.ne_bot hk x
          set r : ℝ := (k x).toReal
          have hkx_eq : k x = (r : EReal) := by
            simpa [r] using (EReal.coe_toReal (x := k x) hkx_top hkx_bot).symm
          have hr0 : 0 ≤ r := by
            have : (0 : EReal) ≤ (r : EReal) := by
              simpa [hkx_eq] using (hk.2.1 x)
            exact (EReal.coe_le_coe_iff).1 this
          have hforall : ∀ δ > 0, dotProduct x xStar ≤ μ * (r + δ) := by
            intro δ hδ
            have hxr : (x, r + δ) ∈
                epigraph (S := (Set.univ : Set (Fin n → ℝ))) k := by
              have hle : k x ≤ ((r + δ : ℝ) : EReal) := by
                have : (r : EReal) ≤ ((r + δ : ℝ) : EReal) := by
                  exact_mod_cast (by linarith)
                simpa [hkx_eq] using this
              simpa [mem_epigraph_univ_iff] using hle
            have hineq' := hineq (x := x) (r := r + δ) hxr
            simpa [mul_comm, mul_left_comm, mul_assoc] using hineq'
          have hdot : dotProduct x xStar ≤ μ * r := by
            by_cases hμ0' : μ = 0
            · have hδ := hforall 1 (by linarith)
              simpa [hμ0'] using hδ
            · have hμpos : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm hμ0')
              refine le_of_forall_pos_le_add ?_
              intro δ hδ
              have hδpos : 0 < δ / μ := div_pos hδ hμpos
              have hδ' := hforall (δ / μ) hδpos
              have hcalc : μ * (r + δ / μ) = μ * r + δ := by
                calc
                  μ * (r + δ / μ) = μ * r + μ * (δ / μ) := by ring
                  _ = μ * r + δ := by
                        have hμne : μ ≠ 0 := ne_of_gt hμpos
                        field_simp [hμne]
              simpa [hcalc] using hδ'
          have hdot' : dotProduct x xStar ≤ (μ + ε) * r := by
            have hμle : μ ≤ μ + ε := by linarith
            have hmul : μ * r ≤ (μ + ε) * r :=
              mul_le_mul_of_nonneg_right hμle hr0
            exact le_trans hdot hmul
          have hdotE :
              ((x ⬝ᵥ xStar : ℝ) : EReal) ≤ (((μ + ε) * r : ℝ) : EReal) := by
            exact_mod_cast hdot'
          have hmulE :
              (((μ + ε) * r : ℝ) : EReal) =
                ((μ + ε : ℝ) : EReal) * k x := by
            simp [hkx_eq, EReal.coe_mul, mul_comm]
          simpa [hmulE] using hdotE
    have hle_eps :
        ∀ ε > 0, polarGauge k xStar ≤ ((μ + ε : ℝ) : EReal) := by
      intro ε hε
      exact sInf_le (hfeas ε hε)
    have htop : polarGauge k xStar ≠ ⊤ := by
      intro htop
      have hle := hle_eps 1 (by linarith)
      have hle' : (⊤ : EReal) ≤ ((μ + 1 : ℝ) : EReal) := by
        simpa [htop] using hle
      exact (not_le_of_gt (EReal.coe_lt_top (μ + 1))) hle'
    have hbot : polarGauge k xStar ≠ ⊥ := polarGauge_ne_bot (k := k) xStar
    set a : ℝ := (polarGauge k xStar).toReal
    have ha : polarGauge k xStar = (a : EReal) := by
      simpa [a] using (EReal.coe_toReal (x := polarGauge k xStar) htop hbot).symm
    have hale : a ≤ μ := by
      refine le_of_forall_pos_le_add ?_
      intro ε hε
      have hle := hle_eps ε hε
      have hle' : (a : EReal) ≤ ((μ + ε : ℝ) : EReal) := by
        simpa [ha] using hle
      exact (EReal.coe_le_coe_iff).1 hle'
    have hleE : polarGauge k xStar ≤ (μ : EReal) := by
      have hle' : (a : EReal) ≤ (μ : EReal) := (EReal.coe_le_coe_iff).2 hale
      simpa [ha] using hle'
    exact (mem_epigraph_univ_iff (f := polarGauge k) (x := xStar) (μ := μ)).2 hleE

/-- The real-height epigraph of the polar of a gauge `k` is closed in `(Fin n → ℝ) × ℝ`. -/
lemma polarGauge.isClosed_epigraph {n : ℕ} {k : (Fin n → ℝ) → EReal} (hk : IsGauge k) :
    IsClosed (epigraph (S := (Set.univ : Set (Fin n → ℝ))) (polarGauge k)) := by
  classical
  let E₂ := EuclideanSpace ℝ (Fin n)
  let H₂ := WithLp 2 (E₂ × ℝ)
  let eH := eH_transport_to_H2 n
  let σ₂ : H₂ → H₂ := fun p => WithLp.toLp 2 (- (WithLp.ofLp p).1, (WithLp.ofLp p).2)
  let S₂ : Set H₂ := eH.symm '' epigraph (S := (Set.univ : Set (Fin n → ℝ))) k
  let A : Set H₂ := σ₂ ⁻¹' (ProperCone.innerDual (E := H₂) S₂ : Set H₂)
  have hAeq :
      A = (ProperCone.innerDual (E := H₂) (σ₂ ⁻¹' S₂) : Set H₂) := by
    simpa [A, E₂, H₂, σ₂] using
      (innerDual_preimage_signflip (n := n) (A := S₂)).symm
  have hAclosed : IsClosed A := by
    simpa [hAeq] using (ProperCone.isClosed (C := ProperCone.innerDual (E := H₂) (σ₂ ⁻¹' S₂)))
  have hset :
      epigraph (S := (Set.univ : Set (Fin n → ℝ))) (polarGauge k) =
        (fun p => eH.symm p) ⁻¹' A := by
    ext p
    rcases p with ⟨xStar, μ⟩
    simpa [A, E₂, H₂, eH, σ₂, S₂] using
      (polarGauge.mem_epigraph_iff_innerDual (hk := hk) (xStar := xStar) (μ := μ))
  have hpre : IsClosed ((fun p => eH.symm p) ⁻¹' A) :=
    hAclosed.preimage eH.symm.continuous
  simpa [hset] using hpre

/-- The double polar of a gauge equals the slice infimum of its epigraph closure. -/
theorem polarGauge.bipolar_eq_epigraphClosureInf {n : ℕ}
    {k : (Fin n → ℝ) → EReal} (hk : IsGauge k) :
    polarGauge (polarGauge k) = epigraphClosureInf k := by
  classical
  let E₂ := EuclideanSpace ℝ (Fin n)
  let H₂ := WithLp 2 (E₂ × ℝ)
  let eH := eH_transport_to_H2 n
  let σ₂ : H₂ → H₂ := fun p => WithLp.toLp 2 (- (WithLp.ofLp p).1, (WithLp.ofLp p).2)
  let S₂ : Set H₂ := eH.symm '' epigraph (S := (Set.univ : Set (Fin n → ℝ))) k
  have hkPolar : IsGauge (polarGauge k) := polarGauge_isGauge (k := k)
  have hT :
      eH.symm '' epigraph (S := (Set.univ : Set (Fin n → ℝ))) (polarGauge k) =
        σ₂ ⁻¹' (ProperCone.innerDual (E := H₂) S₂ : Set H₂) := by
    ext p
    constructor
    · intro hp
      rcases hp with ⟨q, hq, rfl⟩
      rcases q with ⟨xStar, μ⟩
      have hmem :=
        (polarGauge.mem_epigraph_iff_innerDual
            (hk := hk) (xStar := xStar) (μ := μ)).1 hq
      simpa [E₂, H₂, eH, σ₂, S₂] using hmem
    · intro hp
      refine ⟨eH p, ?_, by simp⟩
      have hmem :
          σ₂ (eH.symm (eH p)) ∈
            (ProperCone.innerDual (E := H₂) S₂ : Set H₂) := by
        simpa [E₂, H₂, eH, σ₂, S₂] using hp
      simpa [E₂, H₂, eH, σ₂, S₂] using
        (polarGauge.mem_epigraph_iff_innerDual
            (hk := hk) (xStar := (eH p).1) (μ := (eH p).2)).2 hmem
  have hT2 :
      eH.symm '' epigraph (S := (Set.univ : Set (Fin n → ℝ))) (polarGauge (polarGauge k)) =
        σ₂ ⁻¹'
          (ProperCone.innerDual (E := H₂)
              (eH.symm '' epigraph (S := (Set.univ : Set (Fin n → ℝ))) (polarGauge k)) :
            Set H₂) := by
    ext p
    constructor
    · intro hp
      rcases hp with ⟨q, hq, rfl⟩
      rcases q with ⟨xStar, μ⟩
      have hmem :=
        (polarGauge.mem_epigraph_iff_innerDual
            (hk := hkPolar) (xStar := xStar) (μ := μ)).1 hq
      simpa [E₂, H₂, eH, σ₂] using hmem
    · intro hp
      refine ⟨eH p, ?_, by simp⟩
      have hmem :
          σ₂ (eH.symm (eH p)) ∈
            (ProperCone.innerDual (E := H₂)
                (eH.symm '' epigraph (S := (Set.univ : Set (Fin n → ℝ))) (polarGauge k)) :
              Set H₂) := by
        simpa [E₂, H₂, eH, σ₂] using hp
      simpa [E₂, H₂, eH, σ₂] using
        (polarGauge.mem_epigraph_iff_innerDual
            (hk := hkPolar) (xStar := (eH p).1) (μ := (eH p).2)).2 hmem
  have hT2' :
      eH.symm '' epigraph (S := (Set.univ : Set (Fin n → ℝ))) (polarGauge (polarGauge k)) =
        σ₂ ⁻¹' (ProperCone.innerDual (E := H₂)
          (σ₂ ⁻¹' (ProperCone.innerDual (E := H₂) S₂ : Set H₂)) : Set H₂) := by
    simpa [hT] using hT2
  have hT2'' :
      eH.symm '' epigraph (S := (Set.univ : Set (Fin n → ℝ))) (polarGauge (polarGauge k)) =
        (ProperCone.innerDual (E := H₂)
            (ProperCone.innerDual (E := H₂) S₂ : Set H₂) : Set H₂) := by
    have hcomm :
        (ProperCone.innerDual (E := H₂) (σ₂ ⁻¹' (ProperCone.innerDual (E := H₂) S₂ : Set H₂)) :
          Set H₂) =
          σ₂ ⁻¹'
            (ProperCone.innerDual (E := H₂)
                (ProperCone.innerDual (E := H₂) S₂ : Set H₂) : Set H₂) := by
      simpa [E₂, H₂, σ₂] using
        (innerDual_preimage_signflip (n := n)
          (A := (ProperCone.innerDual (E := H₂) S₂ : Set H₂)))
    have hpre :
        σ₂ ⁻¹'
            (σ₂ ⁻¹'
                (ProperCone.innerDual (E := H₂)
                    (ProperCone.innerDual (E := H₂) S₂ : Set H₂) : Set H₂)) =
          (ProperCone.innerDual (E := H₂)
              (ProperCone.innerDual (E := H₂) S₂ : Set H₂) : Set H₂) := by
      ext p
      have hσ : σ₂ (σ₂ p) = p := by
        simpa [E₂, H₂, σ₂] using (signflip_H2_involutive (n := n) (p := p))
      simp [Set.preimage_preimage, hσ]
    calc
      eH.symm '' epigraph (S := (Set.univ : Set (Fin n → ℝ))) (polarGauge (polarGauge k))
          = σ₂ ⁻¹'
              (σ₂ ⁻¹'
                  (ProperCone.innerDual (E := H₂)
                      (ProperCone.innerDual (E := H₂) S₂ : Set H₂) : Set H₂)) := by
              simpa [hcomm] using hT2'
      _ = (ProperCone.innerDual (E := H₂)
              (ProperCone.innerDual (E := H₂) S₂ : Set H₂) : Set H₂) := hpre
  have hH2 :
      eH.symm '' epigraph (S := (Set.univ : Set (Fin n → ℝ))) (polarGauge (polarGauge k)) =
        closure ((ConvexCone.hull ℝ (Set.insert (0 : H₂) S₂) : ConvexCone ℝ H₂) : Set H₂) := by
    calc
      eH.symm '' epigraph (S := (Set.univ : Set (Fin n → ℝ))) (polarGauge (polarGauge k))
          = (ProperCone.innerDual (E := H₂)
              (ProperCone.innerDual (E := H₂) S₂ : Set H₂) : Set H₂) := hT2''
      _ =
          closure ((ConvexCone.hull ℝ (Set.insert (0 : H₂) S₂) : ConvexCone ℝ H₂) : Set H₂) := by
            simpa using
              (ProperCone.innerDual_innerDual_eq_closure_hull_insert_zero S₂)
  -- `S₂` is already a convex cone containing `0`, so the cone hull is `S₂`.
  let C2 : ConvexCone ℝ H₂ :=
    { carrier := S₂
      smul_mem' := by
        intro c hc p hp
        rcases hp with ⟨q, hq, hqeq⟩
        refine ⟨c • q, (epigraph_isConvexCone_of_isGauge hk).smul_mem hc hq, ?_⟩
        calc
          eH.symm (c • q) = c • eH.symm q := eH.symm.map_smul c q
          _ = c • p := by simp [hqeq]
      add_mem' := by
        intro p hp q hq
        rcases hp with ⟨p' : (Fin n → ℝ) × ℝ, hp', hpeq⟩
        rcases hq with ⟨q' : (Fin n → ℝ) × ℝ, hq', hqeq⟩
        refine ⟨p' + q',
          (epigraph_isConvexCone_of_isGauge hk).add_mem hp' hq', ?_⟩
        calc
          eH.symm (p' + q') = eH.symm p' + eH.symm q' := eH.symm.map_add p' q'
          _ = p + q := by simp [hpeq, hqeq]
    }
  have h0 : (0 : H₂) ∈ S₂ := by
    refine ⟨((0 : Fin n → ℝ), (0 : ℝ)), ?_, ?_⟩
    · have h0le : k (0 : Fin n → ℝ) ≤ (0 : EReal) := by
        simp [hk.2.2.2]
      exact (mem_epigraph_univ_iff (f := k) (x := 0) (μ := (0 : ℝ))).2 h0le
    · exact eH.symm.map_zero
  have hHull_eq :
      ((ConvexCone.hull ℝ (Set.insert (0 : H₂) S₂) : ConvexCone ℝ H₂) : Set H₂) = S₂ := by
    apply Set.Subset.antisymm
    · intro x hx
      have hsub :
          ConvexCone.hull ℝ (Set.insert (0 : H₂) S₂) ≤ C2 :=
        (ConvexCone.hull_le_iff (C := C2) (s := Set.insert (0 : H₂) S₂)).2 (by
          intro y hy
          rcases (Set.mem_insert_iff).1 hy with rfl | hy'
          · simpa [C2] using h0
          · simpa [C2] using hy')
      have hx' : x ∈ (C2 : Set H₂) := hsub hx
      simpa [C2] using hx'
    · intro x hx
      exact ConvexCone.subset_hull (R := ℝ) (s := Set.insert (0 : H₂) S₂)
        (Set.mem_insert_of_mem (0 : H₂) hx)
  have hH2' :
      eH.symm '' epigraph (S := (Set.univ : Set (Fin n → ℝ))) (polarGauge (polarGauge k)) =
        closure S₂ := by
    simpa [hHull_eq] using hH2
  have himage :
      eH '' closure S₂ = closure (eH '' S₂) := by
    simpa using (eH.toHomeomorph.image_closure (s := S₂))
  have himage' :
      eH '' S₂ = epigraph (S := (Set.univ : Set (Fin n → ℝ))) k := by
    ext p
    constructor
    · intro hp
      rcases hp with ⟨u, hu, rfl⟩
      rcases hu with ⟨q, hq, rfl⟩
      simpa using hq
    · intro hp
      refine ⟨eH.symm p, ?_, by simp⟩
      exact ⟨p, hp, by simp⟩
  have hset :
      epigraph (S := (Set.univ : Set (Fin n → ℝ))) (polarGauge (polarGauge k)) =
        closure (epigraph (S := (Set.univ : Set (Fin n → ℝ))) k) := by
    have hpre :
        epigraph (S := (Set.univ : Set (Fin n → ℝ))) (polarGauge (polarGauge k)) =
          eH '' closure S₂ := by
      ext p
      constructor
      · intro hp
        have hx : eH.symm p ∈ eH.symm '' epigraph
            (S := (Set.univ : Set (Fin n → ℝ))) (polarGauge (polarGauge k)) := ⟨p, hp, rfl⟩
        have hx' : eH.symm p ∈ closure S₂ := by
          simpa [hH2'] using hx
        exact ⟨eH.symm p, hx', by simp⟩
      · intro hp
        rcases hp with ⟨u, hu, rfl⟩
        have hu' : u ∈ eH.symm '' epigraph
            (S := (Set.univ : Set (Fin n → ℝ))) (polarGauge (polarGauge k)) := by
          simpa [hH2'] using hu
        rcases hu' with ⟨p, hp, hpe⟩
        have hp' : p = eH u := by
          have := congrArg eH hpe
          simpa using this
        simpa [hp'] using hp
    calc
      epigraph (S := (Set.univ : Set (Fin n → ℝ))) (polarGauge (polarGauge k))
          = eH '' closure S₂ := hpre
      _ = closure (eH '' S₂) := himage
      _ = closure (epigraph (S := (Set.univ : Set (Fin n → ℝ))) k) := by simp [himage']
  have hepi : realEpigraph (polarGauge (polarGauge k)) = realEpigraph (epigraphClosureInf k) := by
    rw [← epigraph_univ_eq_realEpigraph, ← epigraph_univ_eq_realEpigraph,
      hset, closure_epigraph_eq_epigraph_sInf]
  exact le_antisymm
    (realEpigraph_subset_realEpigraph_iff.mp hepi.symm.subset)
    (realEpigraph_subset_realEpigraph_iff.mp hepi.subset)

/-- The polar of a gauge is a closed gauge, and its double polar is the epigraph-closure
infimum. If the original gauge is the coerced real gauge of a nonempty convex set whose
nonnegative dilates cover the space, its polar equals that set's coordinate support. -/
theorem polarGauge.closed_bipolar_support {n : ℕ} {k : (Fin n → ℝ) → EReal} (hk : IsGauge k) :
    IsGauge (polarGauge k) ∧
      IsClosed (epigraph Set.univ (polarGauge k)) ∧
        polarGauge (polarGauge k) = epigraphClosureInf k ∧
          ∀ C : Set (Fin n → ℝ),
            C.Nonempty →
              Convex ℝ C →
                (∀ x : Fin n → ℝ, ∃ r : ℝ, 0 ≤ r ∧ ∃ y ∈ C, x = r • y) →
                  k = (fun x => (gauge C x : EReal)) →
                    polarGauge k = SupportFunction.coordinate C := by
  refine ⟨polarGauge_isGauge k, polarGauge.isClosed_epigraph hk,
    polarGauge.bipolar_eq_epigraphClosureInf hk, ?_⟩
  intro C hCne _ hCabs hkC
  rw [hkC]
  exact polarGauge.gauge_eq_coordinateSupport hCne hCabs

/-- Closed gauges are fixed by double polarity. -/
lemma polarGauge_involutive_of_isGauge_isClosed_epigraph {n : ℕ} {k : (Fin n → ℝ) → EReal}
    (hk : IsGauge k)
    (hclosed : IsClosed (epigraph (S := (Set.univ : Set (Fin n → ℝ))) k)) :
    polarGauge (polarGauge k) = k := by
  exact (polarGauge.bipolar_eq_epigraphClosureInf hk).trans
    (epigraphClosureInf_eq_of_isClosed_epigraph hclosed)

/-- If `k` is a closed gauge and `kPolar` is its polar, then the polar of
`kPolar` is `k`. -/
theorem IsClosedGauge.polar_eq_of_polar_eq {n : ℕ} {k kPolar : (Fin n → ℝ) → EReal}
    (hk : IsClosedGauge k) (hpol : polarGauge k = kPolar) : polarGauge kPolar = k := by
  rw [← hpol]
  exact polarGauge_involutive_of_isGauge_isClosed_epigraph hk.1 hk.2

/-- The unit sublevels of a closed gauge and its polar gauge are polar to each other
under the coordinate dot product. -/
theorem polarGauge.unitSublevels_polar_pair {n : ℕ} {k : (Fin n → ℝ) → EReal}
    (hk : IsClosedGauge k) :
    let C : Set (Fin n → ℝ) := {x | k x ≤ (1 : EReal)}
    let CStar : Set (Fin n → ℝ) := {xStar | polarGauge k xStar ≤ (1 : EReal)}
    CStar = {xStar | ∀ x ∈ C, (x ⬝ᵥ xStar : ℝ) ≤ 1} ∧
      C = {x | ∀ xStar ∈ CStar, (x ⬝ᵥ xStar : ℝ) ≤ 1} := by
  dsimp only
  refine ⟨unitSublevel_polarGauge_eq_polarSet hk.1, ?_⟩
  have h := unitSublevel_polarGauge_eq_polarSet (polarGauge_isGauge (k := k))
  dsimp only at h
  rw [polarGauge_involutive_of_isGauge_isClosed_epigraph hk.1 hk.2] at h
  simpa only [dotProduct_comm] using h

/-- The polar gauge of a closed gauge is again a closed gauge. -/
lemma polarGauge_mapsTo_closedGauges {n : ℕ} {k : (Fin n → ℝ) → EReal} :
    (IsGauge k ∧ IsClosed (epigraph (S := (Set.univ : Set (Fin n → ℝ))) k)) →
      (IsGauge (polarGauge k) ∧
        IsClosed (epigraph (S := (Set.univ : Set (Fin n → ℝ))) (polarGauge k))) := by
  intro hk
  refine ⟨polarGauge_isGauge (k := k), ?_⟩
  simpa using (polarGauge.isClosed_epigraph (k := k) hk.1)

/-- Gauge polarity is a bijection on gauges with closed real-height epigraphs,
with the same polarity map as its inverse. -/
theorem polarGauge.bijOn_closedGauges {n : ℕ} :
    Set.BijOn (fun k : (Fin n → ℝ) → EReal => polarGauge k)
      {k | IsGauge k ∧ IsClosed (epigraph (S := (Set.univ : Set (Fin n → ℝ))) k)}
      {k | IsGauge k ∧ IsClosed (epigraph (S := (Set.univ : Set (Fin n → ℝ))) k)} := by
  refine ⟨?hmap, ?hrest⟩
  · intro k hk
    exact polarGauge_mapsTo_closedGauges (k := k) hk
  · refine ⟨?hinj, ?hsurj⟩
    · intro k1 hk1 k2 hk2 hpol
      have h1 :
          polarGauge (polarGauge k1) = k1 :=
        polarGauge_involutive_of_isGauge_isClosed_epigraph hk1.1 hk1.2
      have h2 :
          polarGauge (polarGauge k2) = k2 :=
        polarGauge_involutive_of_isGauge_isClosed_epigraph hk2.1 hk2.2
      have hpol' := congrArg polarGauge hpol
      simpa [h1, h2] using hpol'
    · intro k hk
      refine ⟨polarGauge k, ?_, ?_⟩
      · exact polarGauge_mapsTo_closedGauges (k := k) hk
      · simpa using
          (polarGauge_involutive_of_isGauge_isClosed_epigraph hk.1 hk.2)

/-- For a nonempty set whose nonnegative dilates cover the space, the polar of its coordinate
support is its coerced real gauge if the coerced function is a gauge with closed epigraph. -/
theorem polarGauge.coordinateSupport_eq_coe_gauge {n : ℕ} {C : Set (Fin n → ℝ)}
    (hCne : C.Nonempty)
    (hCabs : ∀ x : Fin n → ℝ, ∃ lam : ℝ, 0 ≤ lam ∧ x ∈ (fun y => lam • y) '' C)
    (hγ : IsGauge (fun x => (gauge C x : EReal)))
    (hγclosed :
      IsClosed (epigraph (S := (Set.univ : Set (Fin n → ℝ)))
        (fun x => (gauge C x : EReal)))) :
    polarGauge (SupportFunction.coordinate C) = (fun x => (gauge C x : EReal)) := by
  have hpol := polarGauge.gauge_eq_coordinateSupport hCne (by
    intro x
    obtain ⟨r, hr, y, hy, hxy⟩ := hCabs x
    exact ⟨r, hr, y, hy, hxy.symm⟩)
  rw [← hpol]
  exact polarGauge_involutive_of_isGauge_isClosed_epigraph hγ hγclosed

/-- For a closed convex set containing zero whose nonnegative dilates cover the space, its
coerced real gauge and coordinate support are gauges with closed real-height epigraphs and
are polar to each other. -/
theorem coe_gauge_coordinateSupport_closed_polar_pair {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hC0 : (0 : Fin n → ℝ) ∈ C)
    (hCabs : ∀ x : Fin n → ℝ, ∃ lam : ℝ, 0 ≤ lam ∧ x ∈ (fun y => lam • y) '' C) :
    let γ : (Fin n → ℝ) → EReal := fun x => (gauge C x : EReal)
    let δ : (Fin n → ℝ) → EReal := SupportFunction.coordinate C
    (IsGauge γ ∧ IsClosed (epigraph (S := (Set.univ : Set (Fin n → ℝ))) γ)) ∧
      (IsGauge δ ∧ IsClosed (epigraph (S := (Set.univ : Set (Fin n → ℝ))) δ)) ∧
        polarGauge γ = δ ∧ polarGauge δ = γ := by
  dsimp
  have hCne : C.Nonempty := ⟨0, hC0⟩
  have hγ : IsGauge (fun x => (gauge C x : EReal)) :=
    isGauge_coe_gauge
      (C := C) hC_closed hC_conv hC0 hCabs
  have hγclosed :
      IsClosed (epigraph (S := (Set.univ : Set (Fin n → ℝ)))
        (fun x => (gauge C x : EReal))) :=
    isClosed_epigraph_coe_gauge
      (C := C) hC_closed hC_conv hC0 hCabs
  have hpol :
      polarGauge (fun x => (gauge C x : EReal)) = SupportFunction.coordinate C :=
    polarGauge.gauge_eq_coordinateSupport hCne (by
    intro x
    obtain ⟨r, hr, y, hy, hxy⟩ := hCabs x
    exact ⟨r, hr, y, hy, hxy.symm⟩)
  have hδ :
      IsGauge (SupportFunction.coordinate C) ∧
        IsClosed (epigraph (S := (Set.univ : Set (Fin n → ℝ))) (SupportFunction.coordinate C)) := by
    have hmap :=
      (polarGauge_mapsTo_closedGauges (k := fun x => (gauge C x : EReal))
        ⟨hγ, hγclosed⟩)
    simpa [hpol] using hmap
  have hpol' :
      polarGauge (SupportFunction.coordinate C) = (fun x => (gauge C x : EReal)) :=
    polarGauge.coordinateSupport_eq_coe_gauge (C := C) hCne hCabs hγ hγclosed
  refine ⟨⟨hγ, hγclosed⟩, ?_⟩
  refine ⟨hδ, ?_⟩
  exact ⟨hpol, hpol'⟩

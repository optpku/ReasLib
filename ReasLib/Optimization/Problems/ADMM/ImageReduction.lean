/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.FiberInfimum
public import ReasLib.Optimization.Problems.ADMM.MatrixOptimality
public import ReasLib.Optimization.Problems.ADMM.SubgradientGraph
public import ReasLib.Analysis.Convex.Conjugate.Coordinate
public import Mathlib.Data.EReal.Inv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Image reduction for matrix ADMM

A matrix-constrained problem with `A x + B y = b` can be reduced to the image
variables `A x` and `B y - b`, whose sum is zero. The reduced objectives are
Fenchel biconjugates of the corresponding fiber infima divided by a positive
penalty parameter. Supporting planes that factor through a matrix transpose
pass to the fiber infimum and retain contact under biconjugation.

An original KKT triple gives a reduced KKT triple and the scaled optimal value.
Given an original KKT solution, a reduced KKT multiplier scales back to an
optimal multiplier of the original problem.
-/

@[expose] public section

namespace ADMM.ImageReduction

/-- A supporting plane whose normal factors through a transpose descends to an
affine matrix fiber and touches it at the displayed image point. -/
lemma shiftedFiberSupportTransfer {n m : ℕ}
    {φ : (Fin n → ℝ) → EReal} {L : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {p : Fin m → ℝ} {x : Fin n → ℝ}
    (h : ADMM.IsSubgradientAt φ (L.transpose.mulVec p) x) :
    shiftedFiberInf φ L b (L.mulVec x - b) = φ x ∧
      ADMM.IsSubgradientAt (shiftedFiberInf φ L b) p (L.mulVec x - b) := by
  obtain ⟨c, hxvalue, hsupport⟩ := (ADMM.isSubgradientAt_iff _ _ _).mp h
  -- On the displayed fiber, the factored supporting plane has zero increment.
  have hfiberLower : φ x ≤ shiftedFiberInf φ L b (L.mulVec x - b) := by
    rw [shiftedFiberInf_apply]
    refine le_sInf ?_
    intro r hr
    obtain ⟨z, hz, rfl⟩ := hr
    have himage : L.mulVec z - L.mulVec x = 0 := by
      ext i
      have hz_i := congrFun hz i
      simp only [Pi.sub_apply, Pi.zero_apply] at hz_i ⊢
      linarith
    have hdot : dotProduct (L.transpose.mulVec p) (z - x) = 0 := by
      calc
        dotProduct (L.transpose.mulVec p) (z - x) =
            dotProduct (z - x) (L.transpose.mulVec p) := dotProduct_comm _ _
        _ = dotProduct p (L.mulVec (z - x)) :=
          Matrix.dotProduct_transpose_mulVec L (z - x) p
        _ = 0 := by rw [Matrix.mulVec_sub, himage, dotProduct_zero]
    simpa only [hdot, EReal.coe_zero, add_zero] using hsupport z
  have hfiberUpper : shiftedFiberInf φ L b (L.mulVec x - b) ≤ φ x := by
    rw [shiftedFiberInf_apply]
    refine sInf_le ?_
    exact ⟨x, rfl, rfl⟩
  have htouch : shiftedFiberInf φ L b (L.mulVec x - b) = φ x :=
    le_antisymm hfiberUpper hfiberLower
  refine ⟨htouch, ?_⟩
  rw [ADMM.isSubgradientAt_iff]
  refine ⟨c, hxvalue ▸ htouch, ?_⟩
  intro v
  -- Every point in a target fiber inherits the original supporting inequality.
  rw [htouch]
  rw [shiftedFiberInf_apply]
  refine le_sInf ?_
  intro r hr
  obtain ⟨z, hz, rfl⟩ := hr
  have himage : L.mulVec z - L.mulVec x = v - (L.mulVec x - b) := by
    ext i
    have hz_i := congrFun hz i
    simp only [Pi.sub_apply] at hz_i ⊢
    linarith
  have hdot : dotProduct (L.transpose.mulVec p) (z - x) =
      dotProduct p (v - (L.mulVec x - b)) := by
    calc
      dotProduct (L.transpose.mulVec p) (z - x) =
          dotProduct (z - x) (L.transpose.mulVec p) := dotProduct_comm _ _
      _ = dotProduct p (L.mulVec (z - x)) :=
        Matrix.dotProduct_transpose_mulVec L (z - x) p
      _ = dotProduct p (v - (L.mulVec x - b)) := by
        rw [Matrix.mulVec_sub, himage]
  rw [← hdot]
  exact hsupport z

/-- A pointwise affine difference is bounded above by the Fenchel conjugate. -/
private lemma affineDifference_le_fenchelConjugate {n : ℕ}
    (φ : (Fin n → ℝ) → EReal) (x p : Fin n → ℝ) :
    ((dotProduct x p : ℝ) : EReal) - φ x ≤
      ERealConvex.fenchelConjugate φ p := by
  -- The chosen point is one of the affine differences in the defining supremum.
  rw [ERealConvex.fenchelConjugate_apply]
  refine le_sSup ?_
  exact ⟨x, rfl⟩

/-- At a finite supporting point, the Fenchel conjugate attains the associated
affine intercept. -/
private lemma fenchelConjugate_eq_of_subgradient {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} {p x : Fin n → ℝ}
    (h : ADMM.IsSubgradientAt φ p x) :
    ERealConvex.fenchelConjugate φ p =
      ((dotProduct x p : ℝ) : EReal) - φ x := by
  obtain ⟨c, hxvalue, hsupport⟩ := (ADMM.isSubgradientAt_iff _ _ _).mp h
  apply le_antisymm
  · rw [ERealConvex.fenchelConjugate_apply]
    refine sSup_le ?_
    intro r hr
    obtain ⟨z, rfl⟩ := hr
    by_cases hztop : φ z = ⊤
    · simp [hztop]
    · have hzbot : φ z ≠ ⊥ := by
        intro hzbot
        have hzsupport := hsupport z
        rw [hxvalue, hzbot] at hzsupport
        have hfinite : (((c + dotProduct p (z - x) : ℝ) : EReal)) ≤ ⊥ := by
          simpa only [← EReal.coe_add] using hzsupport
        exact EReal.coe_ne_bot _ (le_bot_iff.mp hfinite)
      let d := (φ z).toReal
      have hzvalue : (d : EReal) = φ z := EReal.coe_toReal hztop hzbot
      have hdot : dotProduct p (z - x) = dotProduct z p - dotProduct x p := by
        rw [dotProduct_sub, dotProduct_comm p z, dotProduct_comm p x]
      have hzsupport := hsupport z
      rw [hxvalue, ← hzvalue, hdot, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hzsupport
      rw [← hzvalue, hxvalue, ← EReal.coe_sub, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      linarith
  · exact affineDifference_le_fenchelConjugate φ x p

/-- Fenchel biconjugation preserves a finite supporting plane and its touching
value. -/
private lemma fenchelBiconjugateSupport {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} {p x : Fin n → ℝ}
    (h : ADMM.IsSubgradientAt φ p x) :
    ERealConvex.fenchelBiconjugate φ x = φ x ∧
      ADMM.IsSubgradientAt (ERealConvex.fenchelBiconjugate φ) p x := by
  obtain ⟨c, hxvalue, hsupport⟩ := (ADMM.isSubgradientAt_iff _ _ _).mp h
  have hconjugate := fenchelConjugate_eq_of_subgradient h
  have hlower : φ x ≤ ERealConvex.fenchelBiconjugate φ x := by
    rw [ERealConvex.fenchelBiconjugate_apply,
      ERealConvex.fenchelConjugate_apply]
    refine le_trans ?_ (le_sSup ⟨p, rfl⟩)
    rw [hconjugate, hxvalue, ← EReal.coe_sub, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]
    rw [dotProduct_comm p x]
    ring_nf
    exact le_rfl
  have htouch : ERealConvex.fenchelBiconjugate φ x = φ x :=
    le_antisymm (by
      rw [hxvalue]
      exact ERealConvex.fenchelBiconjugate_le_of_le hxvalue.le) hlower
  refine ⟨htouch, ?_⟩
  rw [ADMM.isSubgradientAt_iff]
  refine ⟨c, htouch.trans hxvalue, ?_⟩
  intro y
  -- The same conjugate term supplies the biconjugate support at every point.
  rw [htouch]
  rw [ERealConvex.fenchelBiconjugate_apply,
    ERealConvex.fenchelConjugate_apply]
  refine le_trans ?_ (le_sSup ⟨p, rfl⟩)
  rw [hconjugate, hxvalue, ← EReal.coe_sub, ← EReal.coe_add,
    ← EReal.coe_sub, EReal.coe_le_coe_iff]
  rw [dotProduct_sub]
  rw [dotProduct_comm x p]
  ring_nf
  exact le_rfl

/-- A real affine epigraph halfspace is convex and closed. -/
private lemma affineEpigraphHalfspace_closedConvex {n : ℕ}
    (p : Fin n → ℝ) (a : ℝ) :
    Convex ℝ {z : (Fin n → ℝ) × ℝ |
        (((dotProduct z.1 p - a : ℝ) : EReal)) ≤ (z.2 : EReal)} ∧
      IsClosed {z : (Fin n → ℝ) × ℝ |
        (((dotProduct z.1 p - a : ℝ) : EReal)) ≤ (z.2 : EReal)} := by
  have hset :
      {z : (Fin n → ℝ) × ℝ |
          (((dotProduct z.1 p - a : ℝ) : EReal)) ≤ (z.2 : EReal)} =
        {z : (Fin n → ℝ) × ℝ | dotProduct z.1 p - a ≤ z.2} := by
    ext z
    exact EReal.coe_le_coe_iff
  rw [hset]
  constructor
  · rw [convex_iff_add_mem]
    intro u hu v hv s t hs ht hst
    simp only [Set.mem_ofPred_eq] at hu hv ⊢
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      add_dotProduct]
    rw [smul_dotProduct, smul_dotProduct]
    simp only [smul_eq_mul]
    have hu' := mul_le_mul_of_nonneg_left hu hs
    have hv' := mul_le_mul_of_nonneg_left hv ht
    calc
      s * dotProduct u.1 p + t * dotProduct v.1 p - a =
          s * dotProduct u.1 p + t * dotProduct v.1 p - (s + t) * a := by
        rw [hst]
        ring
      _ = s * (dotProduct u.1 p - a) + t * (dotProduct v.1 p - a) := by
        ring
      _ ≤ s * u.2 + t * v.2 := add_le_add hu' hv'
  · exact isClosed_le
      ((continuous_fst.dotProduct continuous_const).sub continuous_const)
      continuous_snd

/-- The biconjugate epigraph inequality is the family of all conjugate affine
inequalities. -/
private lemma fenchelBiconjugate_le_coe_iff {n : ℕ}
    (φ : (Fin n → ℝ) → EReal) (x : Fin n → ℝ) (t : ℝ) :
    ERealConvex.fenchelBiconjugate φ x ≤ (t : EReal) ↔
      ∀ p, ((dotProduct p x : ℝ) : EReal) -
        ERealConvex.fenchelConjugate φ p ≤ (t : EReal) := by
  rw [ERealConvex.fenchelBiconjugate_apply,
    ERealConvex.fenchelConjugate_apply]
  constructor
  · intro h p
    refine le_trans ?_ h
    exact le_sSup ⟨p, rfl⟩
  · intro h
    refine sSup_le ?_
    intro r hr
    obtain ⟨p, rfl⟩ := hr
    exact h p

/-- A Fenchel biconjugate with a finite touching support plane is closed,
proper, and convex. -/
private lemma fenchelBiconjugate_isClosedProperConvex_of_subgradient {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} {p x : Fin n → ℝ}
    (h : ADMM.IsSubgradientAt φ p x) :
    ADMM.IsClosedProperConvex (ERealConvex.fenchelBiconjugate φ) := by
  obtain ⟨c, hxvalue, hsupport⟩ := (ADMM.isSubgradientAt_iff _ _ _).mp h
  have hconjugate := fenchelConjugate_eq_of_subgradient h
  have hbiconjugate := fenchelBiconjugateSupport h
  have hconjugate_ne_bot (r : Fin n → ℝ) :
      ERealConvex.fenchelConjugate φ r ≠ ⊥ := by
    intro hrbot
    have hlower := affineDifference_le_fenchelConjugate φ x r
    rw [hrbot, hxvalue, ← EReal.coe_sub] at hlower
    exact EReal.coe_ne_bot _ (le_bot_iff.mp hlower)
  have hepi :
      {z : (Fin n → ℝ) × ℝ |
          ERealConvex.fenchelBiconjugate φ z.1 ≤ (z.2 : EReal)} =
        ⋂ r, {z : (Fin n → ℝ) × ℝ |
          ((dotProduct r z.1 : ℝ) : EReal) -
            ERealConvex.fenchelConjugate φ r ≤ (z.2 : EReal)} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact fenchelBiconjugate_le_coe_iff φ z.1 z.2
  refine ADMM.IsClosedProperConvex.ofEpigraph ?_ ?_ ?_ ?_
  · rw [hepi]
    refine convex_iInter fun r ↦ ?_
    by_cases hrtop : ERealConvex.fenchelConjugate φ r = ⊤
    · have hset :
          {z : (Fin n → ℝ) × ℝ |
              ((dotProduct r z.1 : ℝ) : EReal) -
                ERealConvex.fenchelConjugate φ r ≤ (z.2 : EReal)} = Set.univ := by
          ext z
          simp [hrtop]
      rw [hset]
      exact convex_univ
    · let a := (ERealConvex.fenchelConjugate φ r).toReal
      have hrvalue : (a : EReal) = ERealConvex.fenchelConjugate φ r :=
        EReal.coe_toReal hrtop (hconjugate_ne_bot r)
      have hset :
          {z : (Fin n → ℝ) × ℝ |
              ((dotProduct r z.1 : ℝ) : EReal) -
                ERealConvex.fenchelConjugate φ r ≤ (z.2 : EReal)} =
            {z : (Fin n → ℝ) × ℝ |
              (((dotProduct z.1 r - a : ℝ) : EReal)) ≤ (z.2 : EReal)} := by
        ext z
        simp only [Set.mem_ofPred_eq]
        rw [← hrvalue, ← EReal.coe_sub, dotProduct_comm r z.1]
      rw [hset]
      exact (affineEpigraphHalfspace_closedConvex r a).1
  · rw [hepi]
    refine isClosed_iInter fun r ↦ ?_
    by_cases hrtop : ERealConvex.fenchelConjugate φ r = ⊤
    · have hset :
          {z : (Fin n → ℝ) × ℝ |
              ((dotProduct r z.1 : ℝ) : EReal) -
                ERealConvex.fenchelConjugate φ r ≤ (z.2 : EReal)} = Set.univ := by
          ext z
          simp [hrtop]
      rw [hset]
      exact isClosed_univ
    · let a := (ERealConvex.fenchelConjugate φ r).toReal
      have hrvalue : (a : EReal) = ERealConvex.fenchelConjugate φ r :=
        EReal.coe_toReal hrtop (hconjugate_ne_bot r)
      have hset :
          {z : (Fin n → ℝ) × ℝ |
              ((dotProduct r z.1 : ℝ) : EReal) -
                ERealConvex.fenchelConjugate φ r ≤ (z.2 : EReal)} =
            {z : (Fin n → ℝ) × ℝ |
              (((dotProduct z.1 r - a : ℝ) : EReal)) ≤ (z.2 : EReal)} := by
        ext z
        simp only [Set.mem_ofPred_eq]
        rw [← hrvalue, ← EReal.coe_sub, dotProduct_comm r z.1]
      rw [hset]
      exact (affineEpigraphHalfspace_closedConvex r a).2
  · intro y hybot
    have hlower := affineDifference_le_fenchelConjugate
      (ERealConvex.fenchelConjugate φ) p y
    rw [← ERealConvex.fenchelBiconjugate_apply] at hlower
    rw [hybot, hconjugate, hxvalue, ← EReal.coe_sub,
      ← EReal.coe_sub] at hlower
    exact EReal.coe_ne_bot _ (le_bot_iff.mp hlower)
  · have hxtop : ERealConvex.fenchelBiconjugate φ x ≠ ⊤ := by
      rw [hbiconjugate.1, hxvalue]
      exact EReal.coe_ne_top c
    exact ⟨x, hxtop⟩

/-- Division by a positive real scalar preserves closed proper convexity. -/
private lemma divPositive_isClosedProperConvex {n : ℕ}
    {ψ : (Fin n → ℝ) → EReal} (hψ : ADMM.IsClosedProperConvex ψ)
    {β : ℝ} (hβ : 0 < β) :
    ADMM.IsClosedProperConvex (fun q ↦ ψ q / (β : EReal)) := by
  have hβereal : (0 : EReal) < (β : EReal) := EReal.coe_pos.mpr hβ
  have hepi :
      {z : (Fin n → ℝ) × ℝ | ψ z.1 / (β : EReal) ≤ (z.2 : EReal)} =
        (fun z : (Fin n → ℝ) × ℝ ↦ (z.1, β * z.2)) ⁻¹'
          {z : (Fin n → ℝ) × ℝ | ψ z.1 ≤ (z.2 : EReal)} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [EReal.div_le_iff_le_mul hβereal (EReal.coe_ne_top β), ← EReal.coe_mul]
  refine ADMM.IsClosedProperConvex.ofEpigraph ?_ ?_ ?_ ?_
  · rw [convex_iff_add_mem]
    intro u hu v hv s t hs ht hst
    have hu' : ψ u.1 ≤ ((β * u.2 : ℝ) : EReal) := by
      exact (EReal.div_le_iff_le_mul hβereal (EReal.coe_ne_top β)).mp hu
    have hv' : ψ v.1 ≤ ((β * v.2 : ℝ) : EReal) := by
      exact (EReal.div_le_iff_le_mul hβereal (EReal.coe_ne_top β)).mp hv
    have huepi : (u.1, β * u.2) ∈
        {z : (Fin n → ℝ) × ℝ | ψ z.1 ≤ (z.2 : EReal)} := hu'
    have hvepi : (v.1, β * v.2) ∈
        {z : (Fin n → ℝ) × ℝ | ψ z.1 ≤ (z.2 : EReal)} := hv'
    have hcombo := hψ.epigraph_convex huepi hvepi hs ht hst
    apply (EReal.div_le_iff_le_mul hβereal (EReal.coe_ne_top β)).mpr
    change ψ (s • u.1 + t • v.1) ≤
      (((s * (β * u.2) + t * (β * v.2) : ℝ)) : EReal) at hcombo
    have hscale : s * (β * u.2) + t * (β * v.2) =
        β * (s * u.2 + t * v.2) := by ring
    rw [hscale] at hcombo
    simpa only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul, ← EReal.coe_mul] using hcombo
  · rw [hepi]
    exact hψ.epigraph_closed.preimage
      (Continuous.prodMk continuous_fst (continuous_const.mul continuous_snd))
  · intro q
    induction hq : ψ q using EReal.rec with
    | bot => exact False.elim (hψ.ne_bot q hq)
    | coe r =>
      rw [← EReal.coe_div]
      exact EReal.coe_ne_bot (r / β)
    | top =>
      rw [EReal.top_div_of_pos_ne_top hβereal (EReal.coe_ne_top β)]
      exact top_ne_bot
  · obtain ⟨q, hqtop⟩ := hψ.exists_ne_top
    have hqbot := hψ.ne_bot q
    let r := (ψ q).toReal
    have hqvalue : (r : EReal) = ψ q := EReal.coe_toReal hqtop hqbot
    have hfinite : ψ q / (β : EReal) ≠ ⊤ := by
      rw [← hqvalue, ← EReal.coe_div]
      exact EReal.coe_ne_top (r / β)
    exact ⟨q, hfinite⟩

/-- Dividing a supported extended-real function by a positive scalar divides
its supporting normal by the same scalar. -/
private lemma isSubgradientAt_divPositive {n : ℕ}
    {ψ : (Fin n → ℝ) → EReal} {p x : Fin n → ℝ}
    (h : ADMM.IsSubgradientAt ψ p x) {β : ℝ} (hβ : 0 < β) :
    ADMM.IsSubgradientAt (fun q ↦ ψ q / (β : EReal)) (β⁻¹ • p) x := by
  obtain ⟨c, hxvalue, hsupport⟩ := (ADMM.isSubgradientAt_iff _ _ _).mp h
  rw [ADMM.isSubgradientAt_iff]
  refine ⟨c / β, ?_, ?_⟩
  · rw [hxvalue, ← EReal.coe_div]
  · intro z
    by_cases hztop : ψ z = ⊤
    · rw [hztop, EReal.top_div_of_pos_ne_top
        (EReal.coe_pos.mpr hβ) (EReal.coe_ne_top β)]
      exact le_top
    · have hzbot : ψ z ≠ ⊥ := by
        intro hzbot
        have hzsupport := hsupport z
        rw [hxvalue, hzbot, ← EReal.coe_add] at hzsupport
        exact EReal.coe_ne_bot _ (le_bot_iff.mp hzsupport)
      let d := (ψ z).toReal
      have hzvalue : (d : EReal) = ψ z := EReal.coe_toReal hztop hzbot
      have hzsupport := hsupport z
      rw [hxvalue, ← hzvalue, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hzsupport
      rw [hxvalue, ← hzvalue, ← EReal.coe_div, ← EReal.coe_div,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      simp only [smul_dotProduct, smul_eq_mul]
      have hβne : β ≠ 0 := hβ.ne'
      calc
        c / β + β⁻¹ * dotProduct p (z - x) =
            (c + dotProduct p (z - x)) / β := by field_simp
        _ ≤ d / β := div_le_div_of_nonneg_right hzsupport hβ.le

/-- A finite support plane supplies the complete positive-scaled biconjugate
interface: closed proper convexity, touching, and the scaled support normal. -/
lemma scaledFenchelBiconjugateSupport {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} {p x : Fin n → ℝ}
    (h : ADMM.IsSubgradientAt φ p x) {β : ℝ} (hβ : 0 < β) :
    ADMM.IsClosedProperConvex
        (fun q ↦ ERealConvex.fenchelBiconjugate φ q / (β : EReal)) ∧
      ERealConvex.fenchelBiconjugate φ x = φ x ∧
      ADMM.IsSubgradientAt
        (fun q ↦ ERealConvex.fenchelBiconjugate φ q / (β : EReal))
        (β⁻¹ • p) x := by
  have hsupport := fenchelBiconjugateSupport h
  -- Closed proper convexity and the scaled normal are projections of the two interfaces.
  exact ⟨divPositive_isClosedProperConvex
      (fenchelBiconjugate_isClosedProperConvex_of_subgradient h) hβ,
    hsupport.1, isSubgradientAt_divPositive hsupport.2 hβ⟩

/-- A transpose-factored supporting plane descends to an ordinary matrix
fiber and touches it at the displayed image. -/
lemma fiberSupportTransfer {n m : ℕ}
    {φ : (Fin n → ℝ) → EReal} {L : Matrix (Fin m) (Fin n) ℝ}
    {p : Fin m → ℝ} {x : Fin n → ℝ}
    (h : ADMM.IsSubgradientAt φ (L.transpose.mulVec p) x) :
    fiberInf φ L (L.mulVec x) = φ x ∧
      ADMM.IsSubgradientAt (fiberInf φ L) p (L.mulVec x) := by
  have hshift := shiftedFiberSupportTransfer (b := (0 : Fin m → ℝ)) h
  have hzero : shiftedFiberInf φ L 0 = fiberInf φ L := by
    funext q
    exact shiftedFiberInf_zero φ L q
  rw [hzero] at hshift
  simpa only [sub_zero] using hshift

/-- The first image objective after Fenchel biconjugation and scaling by `β`. -/
noncomputable def reducedFirst {n m : ℕ} (f : (Fin n → ℝ) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (β : ℝ) : (Fin m → ℝ) → EReal :=
  fun q ↦ ERealConvex.fenchelBiconjugate (fiberInf f A) q / (β : EReal)

/-- Evaluation of the first scaled biconjugated image objective. -/
theorem reducedFirst_apply {n m : ℕ} (f : (Fin n → ℝ) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (β : ℝ) (q : Fin m → ℝ) :
    reducedFirst f A β q =
      ERealConvex.fenchelBiconjugate (fiberInf f A) q / (β : EReal) := by
  -- Function application reduces the first objective to its defining quotient.
  rfl

/-- The second affine-image objective after Fenchel biconjugation and scaling by `β`. -/
noncomputable def reducedSecond {n m : ℕ} (g : (Fin n → ℝ) → EReal)
    (B : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (β : ℝ) :
    (Fin m → ℝ) → EReal :=
  fun v ↦ ERealConvex.fenchelBiconjugate (shiftedFiberInf g B b) v / (β : EReal)

/-- Evaluation of the second scaled biconjugated affine-image objective. -/
theorem reducedSecond_apply {n m : ℕ} (g : (Fin n → ℝ) → EReal)
    (B : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (β : ℝ)
    (v : Fin m → ℝ) :
    reducedSecond g B b β v =
      ERealConvex.fenchelBiconjugate (shiftedFiberInf g B b) v /
        (β : EReal) := by
  -- Function application reduces the second objective to its defining quotient.
  rfl

end ADMM.ImageReduction

namespace ADMM.Problem

/-- The image-reduced problem has the scaled biconjugated image objectives,
identity constraint matrices, and zero right-hand side. -/
noncomputable def reduced {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m) (β : ℝ) :
    Problem m m m :=
  ofData (ImageReduction.reducedFirst P.f P.A β)
    (ImageReduction.reducedSecond P.g P.B P.b β) 1 1 0

/-- The first objective of the reduced problem is the scaled first image
objective. -/
theorem reduced_f {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m) (β : ℝ) :
    (P.reduced β).f = ImageReduction.reducedFirst P.f P.A β := by
  rfl

/-- The second objective of the reduced problem is the scaled affine-image
objective. -/
theorem reduced_g {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m) (β : ℝ) :
    (P.reduced β).g = ImageReduction.reducedSecond P.g P.B P.b β := by
  rfl

/-- The first constraint matrix of the reduced problem is the identity. -/
theorem reduced_A {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m) (β : ℝ) :
    (P.reduced β).A = 1 := by
  rfl

/-- The second constraint matrix of the reduced problem is the identity. -/
theorem reduced_B {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m) (β : ℝ) :
    (P.reduced β).B = 1 := by
  rfl

/-- The right-hand side of the reduced problem is zero. -/
theorem reduced_b {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m) (β : ℝ) :
    (P.reduced β).b = 0 := by
  rfl

/-- Every reduced image value is bounded by the corresponding original value,
including at original points outside the effective domain. -/
lemma reduced_f_le {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    (hf : ADMM.IsClosedProperConvex P.f) {β : ℝ} (hβ : 0 < β) (x : Fin n₁ → ℝ) :
    (P.reduced β).f (P.A.mulVec x) ≤ P.f x / (β : EReal) := by
  rw [Problem.reduced_f, ImageReduction.reducedFirst_apply]
  apply EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hβ.le)
  by_cases hx : P.f x = ⊤
  · simp [hx]
  · rw [← EReal.coe_toReal hx (hf.ne_bot x)]
    apply ERealConvex.fenchelBiconjugate_le_of_le
    rw [EReal.coe_toReal hx (hf.ne_bot x)]
    exact ImageReduction.fiberInf_le_of_mulVec_eq P.f P.A rfl

/-- At each affine image `B y - b`, the reduced second objective is at most
the original second objective divided by the positive penalty parameter. -/
lemma reduced_g_le {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    (hg : ADMM.IsClosedProperConvex P.g) {β : ℝ} (hβ : 0 < β) (y : Fin n₂ → ℝ) :
    (P.reduced β).g (P.B.mulVec y - P.b) ≤ P.g y / (β : EReal) := by
  rw [Problem.reduced_g, ImageReduction.reducedSecond_apply]
  apply EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hβ.le)
  by_cases hy : P.g y = ⊤
  · simp [hy]
  · rw [← EReal.coe_toReal hy (hg.ne_bot y)]
    apply ERealConvex.fenchelBiconjugate_le_of_le
    rw [EReal.coe_toReal hy (hg.ne_bot y), ImageReduction.shiftedFiberInf_apply]
    exact sInf_le ⟨y, rfl, rfl⟩

end ADMM.Problem

namespace ADMM.Problem.IsKKT

/-- An original KKT triple supplies the reduced KKT triple, both reduced
regularity facts, the touching values, and the scaled optimal value. -/
lemma reducedBundle {n₁ n₂ m : ℕ} {P : Problem n₁ n₂ m}
    {x : Fin n₁ → ℝ} {y : Fin n₂ → ℝ} {multiplier : Fin m → ℝ}
    (h : P.IsKKT x y multiplier) {β : ℝ} (hβ : 0 < β) :
    (P.reduced β).IsKKT (P.A.mulVec x) (P.B.mulVec y - P.b)
        (β⁻¹ • multiplier) ∧
      ADMM.IsClosedProperConvex (P.reduced β).f ∧
      ADMM.IsClosedProperConvex (P.reduced β).g ∧
      (P.reduced β).f (P.A.mulVec x) = P.f x / (β : EReal) ∧
      (P.reduced β).g (P.B.mulVec y - P.b) = P.g y / (β : EReal) ∧
      (P.reduced β).optimalValue = P.optimalValue / (β : EReal) := by
  have hfirstStationary :
      IsSubgradientAt P.f (P.A.transpose.mulVec (-multiplier)) x := by
    simpa only [Matrix.mulVec_neg] using h.firstStationary
  have hsecondStationary :
      IsSubgradientAt P.g (P.B.transpose.mulVec (-multiplier)) y := by
    simpa only [Matrix.mulVec_neg] using h.secondStationary
  have hfirstFiber := ImageReduction.fiberSupportTransfer hfirstStationary
  have hsecondFiber := ImageReduction.shiftedFiberSupportTransfer
    (b := P.b) hsecondStationary
  have hfirstScaled := ImageReduction.scaledFenchelBiconjugateSupport
    hfirstFiber.2 hβ
  have hsecondScaled := ImageReduction.scaledFenchelBiconjugateSupport
    hsecondFiber.2 hβ
  have hfirstDef : ImageReduction.reducedFirst P.f P.A β =
      (fun q ↦ ERealConvex.fenchelBiconjugate
        (ImageReduction.fiberInf P.f P.A) q / (β : EReal)) := by
    funext q
    exact ImageReduction.reducedFirst_apply P.f P.A β q
  have hsecondDef : ImageReduction.reducedSecond P.g P.B P.b β =
      (fun q ↦ ERealConvex.fenchelBiconjugate
        (ImageReduction.shiftedFiberInf P.g P.B P.b) q / (β : EReal)) := by
    funext q
    exact ImageReduction.reducedSecond_apply P.g P.B P.b β q
  rw [← hfirstDef] at hfirstScaled
  rw [← hsecondDef] at hsecondScaled
  have hfeasible : P.A.mulVec x + (P.B.mulVec y - P.b) = 0 := by
    ext i
    have hfeasible_i := congrFun h.feasible i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hfeasible_i ⊢
    linarith
  have hred :
      (P.reduced β).IsKKT (P.A.mulVec x) (P.B.mulVec y - P.b)
        (β⁻¹ • multiplier) := by
    refine Problem.IsKKT.ofConditions ?_ ?_ ?_
    · simpa [Problem.reduced_f, Problem.reduced_A, Matrix.one_mulVec] using
          hfirstScaled.2.2
    · simpa [Problem.reduced_g, Problem.reduced_B, Matrix.one_mulVec] using
          hsecondScaled.2.2
    · simpa [Problem.reduced_A, Problem.reduced_B, Problem.reduced_b,
        Matrix.one_mulVec] using hfeasible
  have hfirstClosed : ADMM.IsClosedProperConvex (P.reduced β).f := by
    simpa only [Problem.reduced_f] using
      hfirstScaled.1
  have hsecondClosed : ADMM.IsClosedProperConvex (P.reduced β).g := by
    simpa only [Problem.reduced_g] using
      hsecondScaled.1
  have hfirstValue :
      (P.reduced β).f (P.A.mulVec x) = P.f x / (β : EReal) := by
    rw [Problem.reduced_f, ImageReduction.reducedFirst_apply,
      hfirstScaled.2.1, hfirstFiber.1]
  have hsecondValue :
      (P.reduced β).g (P.B.mulVec y - P.b) = P.g y / (β : EReal) := by
    rw [Problem.reduced_g, ImageReduction.reducedSecond_apply,
      hsecondScaled.2.1, hsecondFiber.1]
  have horiginalOptimal := optimalValue_eq_objective h
  have hreducedOptimal := optimalValue_eq_objective hred
  obtain ⟨cx, hxvalue, hxlower⟩ := (isSubgradientAt_iff _ _ _).mp h.firstStationary
  obtain ⟨cy, hyvalue, hylower⟩ := (isSubgradientAt_iff _ _ _).mp h.secondStationary
  have hoptimal :
      (P.reduced β).optimalValue = P.optimalValue / (β : EReal) := by
    rw [hreducedOptimal, horiginalOptimal, Problem.objective_apply,
      Problem.objective_apply, hfirstValue, hsecondValue, hxvalue, hyvalue,
      ← EReal.coe_div, ← EReal.coe_div, ← EReal.coe_add,
      ← EReal.coe_add, ← EReal.coe_div]
    congr 1
    field_simp
  -- The bundle exposes only stable projections to the public reduced-problem API.
  exact ⟨hred, hfirstClosed, hsecondClosed, hfirstValue, hsecondValue, hoptimal⟩

/-- An original KKT triple induces the scaled image-coordinate KKT triple of
the reduced problem. -/
theorem reduced {n₁ n₂ m : ℕ} {P : Problem n₁ n₂ m}
    {x : Fin n₁ → ℝ} {y : Fin n₂ → ℝ} {multiplier : Fin m → ℝ}
    (h : P.IsKKT x y multiplier) {β : ℝ} (hβ : 0 < β) :
    (P.reduced β).IsKKT (P.A.mulVec x) (P.B.mulVec y - P.b)
      (β⁻¹ • multiplier) := by
  -- Project the reduced KKT witness from the support-plane bundle.
  exact (reducedBundle h hβ).1

end ADMM.Problem.IsKKT

namespace ADMM.IsSubgradientAt

/-- A supporting plane for a scaled image objective lifts through its matrix
when the reduced and original values agree at the selected point. -/
lemma pullback_scaled_mulVec {n m : ℕ} {φ : (Fin n → ℝ) → EReal}
    {ψ : (Fin m → ℝ) → EReal} (L : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) {β : ℝ} (hβ : 0 < β) {p : Fin m → ℝ} {x : Fin n → ℝ}
    (hlower : ∀ z, ψ (L.mulVec z - b) ≤ φ z / (β : EReal))
    (hvalue : ψ (L.mulVec x - b) = φ x / (β : EReal))
    (hsub : IsSubgradientAt ψ p (L.mulVec x - b)) :
    IsSubgradientAt φ (L.transpose.mulVec (β • p)) x := by
  obtain ⟨c, hc, hs⟩ := hsub
  have hφx : φ x = ((c * β : ℝ) : EReal) := by
    have h := congrArg (fun a : EReal ↦ a * (β : EReal)) (hc.symm.trans hvalue)
    simpa only [← EReal.coe_mul, EReal.div_mul_cancel (EReal.coe_ne_bot β)
      (EReal.coe_ne_top β) (EReal.coe_ne_zero.mpr hβ.ne')] using h.symm
  refine ⟨c * β, hφx, ?_⟩
  intro z
  have h := (hs (L.mulVec z - b)).trans (hlower z)
  rw [hc, ← EReal.coe_add] at h
  have hmul := (EReal.le_div_iff_mul_le (EReal.coe_pos.mpr hβ) (EReal.coe_ne_top β)).mp h
  rw [← EReal.coe_mul] at hmul
  rw [hφx, ← EReal.coe_add]
  convert hmul using 1
  congr 1
  have hdot : dotProduct (L.transpose.mulVec (β • p)) (z - x) =
      β * dotProduct p ((L.mulVec z - b) - (L.mulVec x - b)) := by
    rw [dotProduct_comm, Matrix.dotProduct_transpose_mulVec,
      smul_dotProduct, smul_eq_mul, Matrix.mulVec_sub, sub_sub_sub_cancel_right]
  rw [hdot]
  ring

end ADMM.IsSubgradientAt

namespace ADMM.Problem

/-- A reduced KKT multiplier lifts to an optimal original multiplier by pairing
it with the already available original primal KKT solution. -/
theorem isOptimalMultiplier_of_reduced_isKKT {n₁ n₂ m : ℕ} (P : Problem n₁ n₂ m)
    (hf : ADMM.IsClosedProperConvex P.f) (hg : ADMM.IsClosedProperConvex P.g)
    (hKKT : ∃ x y multiplier, P.IsKKT x y multiplier) {β : ℝ} (hβ : 0 < β)
    {q v u : Fin m → ℝ} (hred : (P.reduced β).IsKKT q v u) :
    P.IsOptimalMultiplier (β • u) := by
  obtain ⟨x, y, multiplier, hkkt⟩ := hKKT
  have hb := hkkt.reducedBundle hβ
  have hmix := IsSubgradientAt.consensus_mix
    (by simpa [Problem.reduced_A, Problem.reduced_B, Problem.reduced_b] using hb.1.feasible)
    (by simpa [Problem.reduced_A, Problem.reduced_B, Problem.reduced_b] using hred.feasible)
    (by simpa [Problem.reduced_A] using hb.1.firstStationary)
    (by simpa [Problem.reduced_B] using hb.1.secondStationary)
    (by simpa [Problem.reduced_A] using hred.firstStationary)
    (by simpa [Problem.reduced_B] using hred.secondStationary)
  refine ⟨x, y, ?_, ?_, hkkt.feasible⟩
  · have hp := IsSubgradientAt.pullback_scaled_mulVec P.A 0 hβ
      (fun z ↦ by simpa using reduced_f_le P hf hβ z)
      (by simpa using hb.2.2.2.1) (by simpa using hmix.1)
    simpa [smul_neg, Matrix.mulVec_neg] using hp
  · have hp := IsSubgradientAt.pullback_scaled_mulVec P.B P.b hβ
      (reduced_g_le P hg hβ) hb.2.2.2.2.1 hmix.2
    simpa [smul_neg, Matrix.mulVec_neg] using hp

end ADMM.Problem

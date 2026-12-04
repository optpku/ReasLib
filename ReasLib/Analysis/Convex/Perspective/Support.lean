module

public import ReasLib.Analysis.Convex.Conjugate.Scaling
public import ReasLib.Analysis.Convex.Conjugate.DomainSupport
public import ReasLib.Analysis.Convex.Perspective.Closed
import ReasLib.Analysis.Convex.RecessionFunction.Sublinear
import ReasLib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Sequences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

open scoped Topology

namespace ERealConvex

/-- The hypograph of the negative Fenchel conjugate in head-tail coordinates. -/
@[expose] def negConjugateHypograph {n : ℕ} (f : (Fin n → ℝ) → EReal) :
    Set (Fin (n + 1) → ℝ) :=
  {v | (v 0 : EReal) ≤ -fenchelConjugate f (fun i => v i.succ)}

/-- A lifted vector is in the signed conjugate hypograph exactly when its head is at
most the negative Fenchel conjugate evaluated at its tail. -/
theorem mem_negConjugateHypograph_iff {n : ℕ} {f : (Fin n → ℝ) → EReal}
    {v : Fin (n + 1) → ℝ} :
    v ∈ negConjugateHypograph f ↔ (v 0 : EReal) ≤ -fenchelConjugate f (fun i => v i.succ) :=
  Iff.rfl

/-- At positive head, support of the signed conjugate hypograph of a proper convex
function is the Fenchel conjugate of the conjugate scaled by that head, at the tail. -/
theorem coordinate_negConjugateHypograph_pos {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hf_proper : ProperConvexFunctionOn Set.univ f)
    (v : Fin (n + 1) → ℝ) (hpos : 0 < v 0) :
    SupportFunction.coordinate (negConjugateHypograph f) v =
      fenchelConjugate (fun p => (v 0 : EReal) * fenchelConjugate f p) (fun i => v i.succ) := by
  rw [SupportFunction.coordinate_apply, fenchelConjugate_apply]
  have hv : (0 : EReal) ≤ (v 0 : EReal) := EReal.coe_nonneg.mpr hpos.le
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨p, hp, rfl⟩
    have hsplit : dotProduct p v =
        p 0 * v 0 + dotProduct (fun i : Fin n => p i.succ) (fun i => v i.succ) := by
      have h := Matrix.cons_dotProduct (p 0) (Fin.tail p) v
      change dotProduct (Fin.cons (p 0) (Fin.tail p)) v = _ at h
      rw [Fin.cons_self_tail] at h
      exact h
    have hmul := mul_le_mul_of_nonneg_left (mem_negConjugateHypograph_iff.mp hp) hv
    refine le_trans ?_ (le_sSup ⟨fun i : Fin n => p i.succ, rfl⟩)
    dsimp only
    rw [hsplit, EReal.coe_add, EReal.coe_mul, mul_comm ((p 0 : ℝ) : EReal), sub_eq_add_neg,
      ← mul_neg]
    simpa only [add_comm] using add_le_add_left hmul
      ((dotProduct (fun i : Fin n => p i.succ) (fun i => v i.succ) : ℝ) : EReal)
  · rintro _ ⟨p, rfl⟩
    by_cases hp : fenchelConjugate f p = ⊤
    · simp [hp, EReal.coe_mul_top_of_pos hpos, sub_eq_add_neg]
    · let r : ℝ := (fenchelConjugate f p).toReal
      have hr : (r : EReal) = fenchelConjugate f p :=
        EReal.coe_toReal hp ((proper_fenchelConjugate_of_proper n hf_proper).2.2 p (by simp))
      refine le_sSup ⟨Matrix.vecCons (-r) p, mem_negConjugateHypograph_iff.mpr ?_, ?_⟩
      · change ((-r : ℝ) : EReal) ≤ -fenchelConjugate f p
        rw [← hr, EReal.coe_neg]
      · dsimp only
        rw [← hr, ← EReal.coe_mul, ← EReal.coe_sub, Matrix.cons_dotProduct]
        congr 1
        change (-r) * v 0 + dotProduct p (fun i => v i.succ) =
          dotProduct p (fun i => v i.succ) - v 0 * r
        ring

/-- At positive head, support of the signed conjugate hypograph of a closed proper
convex function is its right scalar multiple evaluated at the tail. -/
theorem coordinate_negConjugateHypograph_eq_rightScalarMultiple {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf_proper : ProperConvexFunctionOn Set.univ f)
    (v : Fin (n + 1) → ℝ) (hpos : 0 < v 0) :
    SupportFunction.coordinate (negConjugateHypograph f) v =
      rightScalarMultiple f (v 0) (fun i => v i.succ) := by
  rw [coordinate_negConjugateHypograph_pos f hf_proper v hpos,
    fenchelConjugate_mul_eq_rightScalarMultiple _ _ hpos,
    fenchelConjugate_biconjugate_eq_of_closedConvex n f hf_closed.2 hf_closed.1
      (fun x => hf_proper.2.2 x (by simp))]

/-- At zero head, support of the signed conjugate hypograph equals support of the
conjugate's effective domain in the tail direction. -/
theorem coordinate_negConjugateHypograph_zero {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (v : Fin (n + 1) → ℝ) (hzero : v 0 = 0) :
    SupportFunction.coordinate (negConjugateHypograph f) v =
      SupportFunction.coordinate (effectiveDomain Set.univ (fenchelConjugate f))
        (fun i => v i.succ) := by
  simp only [SupportFunction.coordinate_apply]
  congr 1
  ext r
  constructor
  · rintro ⟨p, hp, rfl⟩
    let q : Fin n → ℝ := fun i => p i.succ
    have hq : fenchelConjugate f q ≠ ⊤ := by
      intro ht
      have h := mem_negConjugateHypograph_iff.mp hp
      change (p 0 : EReal) ≤ -fenchelConjugate f q at h
      rw [ht, EReal.neg_top] at h
      exact (not_le_of_gt (EReal.bot_lt_coe _)) h
    refine ⟨q, ?_, ?_⟩
    · rw [effectiveDomain_eq]
      exact ⟨Set.mem_univ _, lt_top_iff_ne_top.mpr hq⟩
    · have hsplit := Matrix.cons_dotProduct (p 0) (Fin.tail p) v
      change dotProduct (Fin.cons (p 0) (Fin.tail p)) v =
        p 0 * v 0 + dotProduct q (fun i => v i.succ) at hsplit
      rw [Fin.cons_self_tail, hzero, mul_zero, zero_add] at hsplit
      exact congrArg (fun a : ℝ => (a : EReal)) hsplit.symm
  · rintro ⟨p, hp, rfl⟩
    have htop : fenchelConjugate f p ≠ ⊤ := by
      rw [effectiveDomain_eq] at hp
      exact ne_of_lt hp.2
    let a : ℝ := -(fenchelConjugate f p).toReal
    refine ⟨Matrix.vecCons a p, mem_negConjugateHypograph_iff.mpr ?_, ?_⟩
    · change (a : EReal) ≤ -fenchelConjugate f p
      rw [show (a : EReal) = -((fenchelConjugate f p).toReal : EReal) from EReal.coe_neg _]
      exact EReal.neg_le_neg_iff.mpr (EReal.le_coe_toReal htop)
    · change ((dotProduct (Matrix.vecCons a p) v : ℝ) : EReal) =
        ((dotProduct p (Matrix.vecTail v) : ℝ) : EReal)
      simp only [Matrix.cons_dotProduct, Matrix.vecHead, hzero, mul_zero, zero_add]

/-- At negative head, support of the signed conjugate hypograph of a proper convex
function is infinite. -/
theorem coordinate_negConjugateHypograph_neg {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hf_proper : ProperConvexFunctionOn Set.univ f)
    (v : Fin (n + 1) → ℝ) (hneg : v 0 < 0) :
    SupportFunction.coordinate (negConjugateHypograph f) v = ⊤ := by
  obtain ⟨p, hp⟩ := properConvexFunctionOn_effectiveDomain_nonempty
    (proper_fenchelConjugate_of_proper n hf_proper)
  have htop : fenchelConjugate f p ≠ ⊤ := by
    rw [effectiveDomain_eq] at hp
    exact ne_of_lt hp.2
  let u : ℝ := (-fenchelConjugate f p).toReal
  have hu : (u : EReal) ≤ -fenchelConjugate f p :=
    EReal.coe_toReal_le (fun h => htop (EReal.neg_eq_bot_iff.mp h))
  rw [SupportFunction.coordinate_apply]
  refine (EReal.eq_top_iff_forall_lt _).mpr ?_
  intro y
  let c := dotProduct p (fun i => v i.succ)
  let a := min u ((y - c) / (v 0) - 1)
  have ha : a < (y - c) / v 0 :=
    (min_le_right _ _).trans_lt (sub_lt_self _ zero_lt_one)
  have hmul := mul_lt_mul_of_neg_right ha hneg
  rw [div_mul_cancel₀ _ hneg.ne] at hmul
  have hy : y < a * v 0 + c := by linarith
  have hm : Matrix.vecCons a p ∈ negConjugateHypograph f := by
    apply mem_negConjugateHypograph_iff.mpr
    change (a : EReal) ≤ -fenchelConjugate f p
    exact (EReal.coe_le_coe_iff.mpr (min_le_left _ _)).trans hu
  refine lt_of_lt_of_le ?_ (le_sSup ⟨Matrix.vecCons a p, hm, rfl⟩)
  apply EReal.coe_lt_coe_iff.mpr
  change y < dotProduct (Matrix.vecCons a p) v
  rw [Matrix.cons_dotProduct]
  exact hy

/-- The coordinate closed perspective of a closed proper convex function is support
of the signed conjugate hypograph. Its branches are right scalar multiplication at
positive head, recession at zero head, and positive infinity at negative head. -/
theorem closedPerspective_eq_coordinate_negConjugateHypograph
    {n : ℕ} (f : (Fin n → ℝ) → EReal) (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf_proper : ProperConvexFunctionOn Set.univ f) :
    (fun v : Fin (n + 1) → ℝ =>
      if 0 < v 0 then rightScalarMultiple f (v 0) (fun i => v i.succ)
      else if v 0 = 0 then recessionFunctionEReal f (fun i => v i.succ)
      else ⊤) = SupportFunction.coordinate (negConjugateHypograph f) := by
  funext v
  by_cases hpos : 0 < v 0
  · rw [if_pos hpos, coordinate_negConjugateHypograph_eq_rightScalarMultiple f hf_closed
      hf_proper v hpos]
  · rw [if_neg hpos]
    by_cases hzero : v 0 = 0
    · rw [if_pos hzero, coordinate_negConjugateHypograph_zero f v hzero,
        effectiveDomain_univ_eq_effective_domain, support_domain_conjugate_eq_recession f
          hf_proper hf_closed]
    · rw [if_neg hzero, coordinate_negConjugateHypograph_neg f hf_proper v
        (lt_of_le_of_ne (le_of_not_gt hpos) hzero)]

open ERealFunction
open scoped Topology

private theorem closedPerspective_eq_support_cons {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hf_closed : ClosedConvexFunction f) (hp : ProperConvexFunctionOn Set.univ f)
    (lam : ℝ) (x : Fin n → ℝ) :
    closedPerspectiveOfEReal f (lam, x) =
      SupportFunction.coordinate (negConjugateHypograph f) (Matrix.vecCons lam x) := by
  rw [← closedPerspective_eq_coordinate_negConjugateHypograph f hf_closed hp]
  change closedPerspectiveOfEReal f (lam, x) =
    (if 0 < lam then rightScalarMultiple f lam x
      else if lam = 0 then recessionFunctionEReal f x else ⊤)
  by_cases hpos : 0 < lam
  · rw [if_pos hpos, rightScalarMultiple_pos hp.1 hpos,
      closedPerspectiveOfEReal_apply_of_pos _ hpos]
  · simp [closedPerspectiveOfEReal, hpos]

private theorem mem_closedPerspective_epigraph_iff_halfspaces {n : ℕ}
    {f : (Fin n → ℝ) → EReal} (hf_closed : ClosedConvexFunction f)
    (hp : ProperConvexFunctionOn Set.univ f) {q : (ℝ × (Fin n → ℝ)) × ℝ} :
    q ∈ realEpigraph (closedPerspectiveOfEReal f) ↔
      ∀ v ∈ negConjugateHypograph f, v 0 * q.1.1 + dotProduct (Fin.tail v) q.1.2 ≤ q.2 := by
  rcases q with ⟨⟨lam, x⟩, μ⟩
  rw [mem_realEpigraph, closedPerspective_eq_support_cons f hf_closed hp,
    SupportFunction.coordinate_le_coe_iff]
  have hdot (v : Fin (n + 1) → ℝ) :
      dotProduct v (Matrix.vecCons lam x) =
        v 0 * lam + dotProduct (Fin.tail v) x := by
    rw [dotProduct_comm v, Matrix.cons_dotProduct]
    change lam * v 0 + dotProduct x (Fin.tail v) = _
    rw [mul_comm lam, dotProduct_comm x]
  simp only [hdot]

/-- A real-height epigraph point `((lam, x), μ)` of the closed perspective of a nonnegative
closed convex function with `f 0 = 0` satisfies
`x ⬝ᵥ y ≤ μ + lam * (fenchelConjugate f y).toReal` throughout the conjugate's effective domain. -/
theorem dotProduct_le_of_mem_closedPerspective_epigraph {n : ℕ}
    {f : (Fin n → ℝ) → EReal} (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_closed : ClosedConvexFunction f) (hf0 : f 0 = 0)
    {q : (ℝ × (Fin n → ℝ)) × ℝ} (hq : q ∈ realEpigraph (closedPerspectiveOfEReal f))
    (y : Fin n → ℝ) (hy : y ∈ effectiveDomain Set.univ (fenchelConjugate f)) :
    dotProduct q.1.2 y ≤ q.2 + q.1.1 * (fenchelConjugate f y).toReal := by
  have hp := properConvexFunctionOn_of_nonneg_closedConvex_zero hf_nonneg hf_closed hf0
  have htop : fenchelConjugate f y ≠ ⊤ := by
    rw [effectiveDomain_eq] at hy
    exact ne_of_lt hy.2
  have hbot := (proper_fenchelConjugate_of_proper n hp).2.2 y (Set.mem_univ y)
  let a : ℝ := (fenchelConjugate f y).toReal
  have ha : (a : EReal) = fenchelConjugate f y := EReal.coe_toReal htop hbot
  have hv : Matrix.vecCons (-a) y ∈ negConjugateHypograph f := by
    apply mem_negConjugateHypograph_iff.mpr
    change ((-a : ℝ) : EReal) ≤ -fenchelConjugate f y
    rw [EReal.coe_neg, ha]
  have h := (mem_closedPerspective_epigraph_iff_halfspaces hf_closed hp).mp hq _ hv
  change -a * q.1.1 + dotProduct y q.1.2 ≤ q.2 at h
  rw [dotProduct_comm]
  linarith

/-- The real-height epigraph of the closed perspective of a nonnegative closed convex
function with `f 0 = 0` is closed. -/
theorem isClosed_closedPerspective_epigraph {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_closed : ClosedConvexFunction f) (hf0 : f 0 = 0) :
    IsClosed (realEpigraph (closedPerspectiveOfEReal f)) := by
  have hp := properConvexFunctionOn_of_nonneg_closedConvex_zero hf_nonneg hf_closed hf0
  have heq : realEpigraph (closedPerspectiveOfEReal f) =
      ⋂ v : negConjugateHypograph f,
        {q : (ℝ × (Fin n → ℝ)) × ℝ | v.val 0 * q.1.1 + dotProduct (Fin.tail v.val) q.1.2 ≤ q.2} := by
    ext q
    simp only [Set.mem_iInter, Set.mem_setOf_eq,
      mem_closedPerspective_epigraph_iff_halfspaces hf_closed hp, Subtype.forall]
  rw [heq]
  apply isClosed_iInter
  intro v
  have hscale : Continuous (fun q : (ℝ × (Fin n → ℝ)) × ℝ ↦ q.1.1) :=
    continuous_fst.comp continuous_fst
  have hvec : Continuous (fun q : (ℝ × (Fin n → ℝ)) × ℝ ↦ q.1.2) :=
    continuous_snd.comp continuous_fst
  have hdot : Continuous (fun q : (ℝ × (Fin n → ℝ)) × ℝ ↦ dotProduct (Fin.tail v.val) q.1.2) :=
    (continuous_dotProduct_const (Fin.tail v.val)).comp hvec
  exact isClosed_le ((continuous_const.mul hscale).add hdot) continuous_snd

/-- For a nonnegative closed convex function with `f 0 = 0`, the real-height epigraph
of the closed perspective is the closure of its positive-height slice. -/
theorem realEpigraph_closedPerspective_eq_closure_inter_height_pos {n : ℕ}
    {f : (Fin n → ℝ) → EReal}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_closed : ClosedConvexFunction f) (hf0 : f 0 = 0) :
    let P := realEpigraph (closedPerspectiveOfEReal f)
    P = closure (P ∩ {q | 0 < q.2}) := by
  dsimp only
  refine subset_antisymm ?_
    (closure_minimal Set.inter_subset_left
      (isClosed_closedPerspective_epigraph hf_nonneg hf_closed hf0))
  rintro ⟨⟨lam, x⟩, μ⟩ hq
  by_cases hμ : 0 < μ
  · exact subset_closure ⟨hq, hμ⟩
  · have hlam := scale_nonneg_of_mem_closedPerspective_epigraph hq
    have hle := mem_realEpigraph.mp hq
    have hμnonneg : 0 ≤ μ :=
      EReal.coe_nonneg.mp ((closedPerspective_nonneg hf_nonneg hf0 hlam).trans hle)
    have hμzero : μ = 0 := le_antisymm (le_of_not_gt hμ) hμnonneg
    subst μ
    refine mem_closure_iff_seq_limit.mpr
      ⟨fun k : ℕ ↦ ((lam, x), 1 / ((k : ℝ) + 1)), ?_, ?_⟩
    · intro k
      have hk : 0 < 1 / ((k : ℝ) + 1) :=
        one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one)
      exact ⟨mem_realEpigraph.mpr (hle.trans (EReal.coe_nonneg.mpr hk.le)), hk⟩
    · exact tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat

/-- The real-height epigraph of the closed perspective of a nonnegative closed convex function
with `f 0 = 0` is the closure of the convex cone generated by `((1, x), μ)` with
`f x ≤ (μ : EReal)`. -/
theorem realEpigraph_closedPerspective_eq_closure_hull {n : ℕ}
    {f : (Fin n → ℝ) → EReal}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_closed : ClosedConvexFunction f) (hf0 : f 0 = 0) :
    realEpigraph (closedPerspectiveOfEReal f) =
      closure (ConvexCone.hull ℝ (perspectiveEpigraphSlice f) : Set _) := by
  have hconv : Convex ℝ (realEpigraph f) := by
    simpa only [ConvexFunction, ConvexFunctionOn, epigraph_univ_eq_realEpigraph] using hf_closed.1
  rw [← epigraph_perspective_eq_cone f hconv]
  refine Set.Subset.antisymm ?_ (closure_minimal ?_
    (isClosed_closedPerspective_epigraph hf_nonneg hf_closed hf0))
  · rintro ⟨⟨lam, x⟩, μ⟩ hq
    have hl : 0 ≤ lam := scale_nonneg_of_mem_closedPerspective_epigraph hq
    rcases hl.eq_or_lt with hl | hl
    · subst lam
      rw [mem_realEpigraph, closedPerspectiveOfEReal_apply_zero] at hq
      let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
      have ht (k : ℕ) : 0 < t k := by
        apply one_div_pos.mpr
        positivity
      have htend : Filter.Tendsto t Filter.atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      refine mem_closure_iff_seq_limit.mpr ⟨fun k ↦ ((t k, x), μ), ?_,
        (htend.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds⟩
      intro k
      rw [mem_realEpigraph, perspective_apply_of_pos _ (ht k)]
      calc
        (t k : EReal) * f ((t k)⁻¹ • x) ≤
            (t k : EReal) * recessionFunctionEReal f ((t k)⁻¹ • x) :=
          mul_le_mul_of_nonneg_left (le_recessionFunctionEReal_of_zero f hf0 _)
            (EReal.coe_nonneg.mpr (ht k).le)
        _ = recessionFunctionEReal f x := by
          rw [← EReal.real_smul_def,
            ← PositivelyHomogeneous.map_smul_of_pos
              (recessionFunctionEReal_posHom_of_nonneg_closedConvex_zero hf_nonneg hf_closed hf0)
              (ht k), smul_inv_smul₀ (ht k).ne']
        _ ≤ (μ : EReal) := hq
    · apply subset_closure
      rw [mem_realEpigraph, perspective_apply_of_pos _ hl]
      simpa only [mem_realEpigraph, closedPerspectiveOfEReal_apply_of_pos _ hl] using hq
  · rintro ⟨⟨lam, x⟩, μ⟩ hq
    rw [mem_realEpigraph] at hq ⊢
    by_cases hl : 0 < lam
    · rwa [perspective_apply_of_pos _ hl, ← closedPerspectiveOfEReal_apply_of_pos _ hl] at hq
    · rw [perspective_apply_of_nonpos _ (le_of_not_gt hl)] at hq
      exact (not_top_le_coe μ hq).elim

end ERealConvex

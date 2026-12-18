/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Orthogonal.History
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conversion from orthogonal blocks to a sup-norm oracle lower bound

The flatness parameter q and the memory length m are charged separately.
The sizes of completed blocks can vary with the available dimension. The final
block may be incomplete and can include the output of the method.
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Orthogonal

open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] {m d k q B T : ℕ}

local notation "V" => EuclideanSpace ℝ ι
variable {S : Type*} {R M ε : ℝ}

omit [Fintype ι] in
/-- Specialize a guaranteed error to the full box. -/
def Accurate (p : Protocol ι S) (R M ε : ℝ) (T : ℕ) : Prop :=
  ∀ (f : V → ℝ) (z : V), ConvexOn ℝ Set.univ f → Controlled f M →
    (∀ i, |z i| ≤ R) → f (p.output (p.run f T)) ≤ f z + ε

private def dilate (p : Protocol ι S) (a c : ℝ) : Protocol ι S where
  initial := p.initial
  query s := a • p.query s
  advance s v := p.advance s (c*v)
  output s := a • p.output s

omit [Fintype ι] in
private theorem dilate_run (p : Protocol ι S) (a c : ℝ) (f : V → ℝ) (j : ℕ) :
    (dilate p a c).run f j = p.run (fun x => c * f (a • x)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Protocol.run, Protocol.run, ih]
    rfl

/-- Conversion used by both constructions. It suffices to beat every protocol on
one convex function, with a controlled global slope and comparison point. -/
theorem Accurate.of_histories (p : Protocol ι S) (hr : 0 < R) (hm : 0 < M)
    (hn : 0 < Fintype.card ι) (hq : 0 < q) {L U gain : ℝ} (hp : 0 < L)
    (hs : 0 < U) (h : Accurate p R M ε T)
    (hist : ∀ a : Protocol ι S, ∃ (f : V → ℝ) (z : V), ConvexOn ℝ Set.univ f ∧
      (∀ x y, f x - f y ≤ L * ‖x-y‖) ∧ (∀ i, |z i| ≤ U / Real.sqrt q) ∧
      f z ≤ -gain ∧ 0 ≤ f (a.output (a.run f T))) :
    M*R * Real.sqrt q * gain ≤ ε * Real.sqrt (Fintype.card ι) * (L * U) := by
  let a := U / (R * Real.sqrt q)
  let c := M / (L * a * Real.sqrt (Fintype.card ι))
  have ha : 0 < a := by unfold a; positivity
  have hpos : 0 < c := by unfold c; positivity
  obtain ⟨f,z,hcv,hlip,hsp,hl,hy⟩ := hist (dilate p a c)
  let F : V → ℝ := fun x => c * f (a • x)
  have cv : ConvexOn ℝ Set.univ F := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ r t hr ht hrt
    have he := hcv.2 (Set.mem_univ (a • x)) (Set.mem_univ (a • y)) hr ht hrt
    simp only [F, smul_add, smul_comm a r, smul_comm a t, smul_eq_mul] at he ⊢
    linarith only [mul_le_mul_of_nonneg_left he hpos.le]
  have ctrl : Controlled F M := by
    intro x y v hv hxy
    have hh := hlip (a • x) (a • y)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg ha.le] at hh
    have hx := norm_bound (x-y) hv (fun i => hxy i)
    unfold F
    rw [← mul_sub]
    refine (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hx ha.le) hp.le)) hpos.le).trans_eq ?_
    unfold c
    field_simp
  have hz' (i : ι) : |(a⁻¹ • z) i| ≤ R := by
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr ha)]
    refine (mul_le_mul_of_nonneg_left (hsp i) (by positivity : 0 ≤ a⁻¹)).trans_eq ?_
    unfold a
    field_simp
  have hs' := h F _ cv ctrl hz'
  rw [dilate_run] at hy
  change 0 ≤ f (a • p.output (p.run F T)) at hy
  change c * f (a • p.output (p.run F T)) ≤ c * f (a • a⁻¹ • z) + ε at hs'
  rw [smul_inv_smul₀ ha.ne'] at hs'
  have hc' : c * gain ≤ ε := by
    linarith only [hs', mul_le_mul_of_nonneg_left hl hpos.le, mul_nonneg hpos.le hy]
  unfold c a at hc'
  field_simp at hc'
  linarith only [hc']

namespace Plan

theorem price_at (P : Plan m d) (p : Protocol ι S) (hr : 0 < R) (hm : 0 < M)
    (C : ℕ → ℕ) (hq : 0 < q) (h0 : C 0 = 0)
    (hc : ∀ j, j ≤ d → C j < C (j+1) ∧
      min m j + (C (j+1)-C j) + q ≤ Fintype.card ι + 1)
    (ht : T < C (d+1)) (h : Accurate p R M ε T) {U : ℝ}
    (hs : 0 < U) (hw : P.spread d ≤ U ∨ P.radius d * Real.sqrt q ≤ U) :
    M*R * Real.sqrt q * P.gain ≤ ε * Real.sqrt (Fintype.card ι) * (P.p d * U) := by
  have h1 := hc 0 (by omega)
  have hn : 0 < Fintype.card ι := by omega
  apply Accurate.of_histories p hr hm hn hq (P.p_pos d) hs h
  intro a
  obtain ⟨f,z,hf,hz,hl,hy⟩ := P.history C hq hc a (Memory.empty V P.r)
    le_rfl (T := T) (by simpa [h0] using ht)
  refine ⟨f,z,hf.convex,hf.lip,?_,hl,hy⟩
  intro i
  rcases hw with hs|hr
  · exact (hz.spread i).trans (div_le_div_of_nonneg_right hs (by positivity))
  rw [le_div_iff₀ (by positivity)]
  have hl : |z i| ≤ P.radius d := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le z i).trans hz.radius
  exact (mul_le_mul_of_nonneg_right hl (by positivity)).trans hr

theorem price (P : Plan m d) (p : Protocol ι S) (hr : 0 < R) (hm : 0 < M)
    (hq : 0 < q) (hc : m + B + q ≤ Fintype.card ι) (_hlo : d * B ≤ T)
    (hhi : T < (d+1)*B) (h : Accurate p R M ε T) :
    M*R * Real.sqrt q * P.gain ≤ ε * Real.sqrt (Fintype.card ι) * (P.p d * P.spread d) := by
  have hb : 0 < B := by by_contra! h'; simp [show B = 0 by omega] at hhi
  refine P.price_at p hr hm (fun j => j*B) hq (by simp) ?_ hhi h (P.spread_pos d) (Or.inl le_rfl)
  intro j hj
  simp only [Nat.succ_mul]
  omega

end Plan

end ValueAdversary.Orthogonal

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Deferred.Terminal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joining two residual windows after a fully exposed reply
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Deferred

namespace Shape

/-- Respond on the right, keeping the previous left slope. The next
interval ends exactly at the zero of the exposed right cut. -/
def Next (s q : Shape) : Prop :=
  q.a = s.a ∧ s.b ≤ q.b ∧ s.h*s.b + q.R + q.L ≤ s.L ∧
  s.h*s.b + q.R ≤ (s.h-q.h)*q.b

variable {s q : Shape} {k : ℕ}

def shift (s q : Shape) := s.h*s.b + q.R

lemma next_cap (hs : s.Good) (hq : q.Good) (hn : s.Next q) (x : ℝ) :
    q.env.cap (s.shift q + x) ≤ s.env.cap x := by
  obtain ⟨ha,hb,_,hd⟩ := hn
  have h0 : 0 ≤ s.shift q := add_nonneg (mul_nonneg hs.h0 hs.pb.le) hq.r0
  have hh : s.shift q / q.b ≤ s.h-q.h := (div_le_iff₀ hq.pb).mpr hd
  have hp := div_nonneg h0 hq.pb.le
  change max _ _ ≤ max _ _
  apply max_le
  · apply le_max_of_le_left
    rw [ha, add_div]
    linarith [div_nonneg h0 hs.pa.le]
  · rw [add_div]
    rcases le_total 0 x with hx|hx
    · apply le_max_of_le_right
      linarith [div_le_div_of_nonneg_left hx hs.pb hb]
    · apply le_max_of_le_left
      linarith [div_nonpos_of_nonpos_of_nonneg hx hs.pa.le,
        div_nonpos_of_nonpos_of_nonneg hx hq.pb.le]

def Branch (s : Shape) (k : ℕ) (x : ℝ) : Prop :=
  ∃ l : Line, ∃ w : Envelope, Fits s.env l ∧ l.atPoint x = s.env.cap x ∧
    w.flat ⊆ s.env.flat ∧ (∀ t ∈ w.flat, l.atPoint t ≤ 0) ∧
    (∀ t, w.cap t ≤ s.env.cap t) ∧ Play k w

lemma branch (hs : s.Good) (hq : q.Good) (hn : s.Next q) (h : q.Can k)
    {x : ℝ} (hx : 0 ≤ x) : s.Branch k x := by
  obtain ⟨w,hw,ha,hp⟩ := h
  have hb := hs.pb
  have hh := mul_nonneg hs.h0 hb.le
  let d := s.shift q
  have h0 : -(s.h*s.b) ∈ s.env.flat :=
    ⟨by linarith [hn.2.2.1,hq.l0,hq.r0], by linarith [hs.r0]⟩
  have hl := increasing hs le_rfl h0 (by simp)
  refine ⟨_, pull w d 1, hl, ?_, ?_, ?_, ?_, hp.pull (by norm_num) d⟩
  · rw [right hs hx]
    change 1/s.b * (x - -(s.h*s.b)) = _
    field_simp
    ring
  · intro t ht
    have hm : d + 1*t ∈ Set.Icc (-q.L) q.R := hw ht
    unfold d shift at hm
    exact ⟨by linarith [hm.1,hn.2.2.1], by linarith [hm.2,hs.r0]⟩
  · intro t ht
    have hm : d + 1*t ∈ Set.Icc (-q.L) q.R := hw ht
    unfold d shift at hm
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one hb.le)
      (show t - -(s.h*s.b) ≤ 0 by linarith [hm.2])
  · intro t
    change w.cap (d + 1*t) ≤ _
    rw [one_mul]
    exact (ha _).trans (next_cap hs hq hn t)

lemma left_branch {x : ℝ} (h : s.swap.Branch k (-x)) : s.Branch k x := by
  obtain ⟨l,w,hl,hx,hsub,hlow,hd,hp⟩ := h
  have he : (-1:ℝ)^2 = 1 := by norm_num
  have hu : pull s.swap.env 0 (-1) = s.env := by rw [← swap_env]; rfl
  have hl' : Fits s.env (l.pull 0 (-1)) := hu ▸ hl.pull he 0
  refine ⟨_, pull w 0 (-1), hl', ?_, ?_, ?_, ?_, hp.pull he 0⟩
  · rw [pull_value he, neg_one_mul, zero_add, hx, swap_env]
    simp [pull]
  · rw [← hu]
    exact fun _ ht => hsub ht
  · intro t ht
    rw [pull_value he]; exact hlow _ ht
  · rw [← hu]
    exact fun t => hd _

theorem node (hs : s.Good) {p : Shape} (hq : q.Good) (hp : p.Good)
    (hn : s.Next q) (hn' : s.swap.Next p) (hc : q.Can (k+1)) (hc' : p.Can (k+1)) :
    s.Can (k+2) := by
  refine ⟨s.env, Set.Subset.rfl, fun _ => le_rfl, ⟨0,neg_nonpos.mpr hs.l0,hs.r0⟩,
    nonneg hs, fun he => by omega, fun x => ?_⟩
  rcases le_total 0 x with hx|hx
  · exact branch hs hq hn hc hx
  · exact left_branch (branch hs.swap hp hn' hc' (neg_nonneg.mpr hx))

end Shape

end ValueAdversary.Deferred

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Orthogonal.Point
public import ReasLib.Optimization.Oracle.ValueLowerBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact adaptive histories for the orthogonal construction

Play one block with a provisional response law. Choose the new
direction after all queries in that block are known. Only the
first queries have to be perpendicular to it. For the last one, its
sign can still be chosen. Early blocks also have fewer old directions
to preserve. The next
protocol uses translated coordinates and restores the previously
committed term by taking a maximum before passing back each value.
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Orthogonal

open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] {m d k q B T : ℕ}

local notation "V" => EuclideanSpace ℝ ι
variable {S : Type*}

private theorem choose_axis {r : Rule m d} (w : Memory V r k) (x : ℕ → V) (z : V)
    (hq : 0 < q) (hc : min m (d-k) + B + q ≤ Fintype.card ι) :
    ∃ u : V, w.Free u ∧ (∀ i, |u i| ≤ 1 / Real.sqrt q) ∧
      (∀ j, j < B → ⟪u,x j⟫ = 0) ∧ 0 ≤ ⟪u,z⟫ := by
  let a : Fin (min m (d-k)) ⊕ Fin B → V := Sum.elim (fun i => w.v i.val) (fun j => x j.val)
  obtain ⟨u, hu, hv, ha⟩ := flat_unit a hq (by simpa using hc)
  have hm : w.Free u := by
    refine ⟨hu, fun i hi => ?_⟩
    by_cases h : i < d-k
    · exact ha (.inl ⟨i,lt_min hi h⟩)
    rw [w.start i (by omega), inner_zero_left]
  have hx (j : ℕ) (hj : j < B) : ⟪u,x j⟫ = 0 :=
    (real_inner_comm _ _).trans (ha (.inr ⟨j,hj⟩))
  rcases le_total 0 ⟪u,z⟫ with h|h
  · exact ⟨u,hm,hv,hx,h⟩
  exact ⟨-u,⟨by rw [norm_neg,hu], fun i hi => by rw [inner_neg_right, hm.2 i hi, neg_zero]⟩,
    fun i => by rw [PiLp.neg_apply, abs_neg]; exact hv i,
    fun j hj => by rw [inner_neg_left, hx j hj, neg_zero], by rwa [inner_neg_left, neg_nonneg]⟩

omit [Fintype ι] in
private theorem replay (p : Protocol ι S) (f g : V → ℝ)
    (h : ∀ i, i < B → f (p.query (p.run g i)) = g (p.query (p.run g i))) :
    p.run f B = p.run g B := by
  induction B with
  | zero => rfl
  | succ B ih =>
    rw [Protocol.run, Protocol.run, ih (fun i hi => h i (by omega)), h B (by omega)]

namespace Plan

variable (P : Plan m d)

/-- A protocol for the suffix, seen from the new center. -/
def suffix (w : Memory V P.r (k+1)) (u : V) (p : Protocol ι S) (B : ℕ) : Protocol ι S where
  initial := p.run (P.tilt w u) B
  query a := p.query a + P.step k • u
  advance a y := p.advance a (max (P.tilt w u (p.query a)) y)
  output a := p.output a + P.step k • u


theorem suffix_run (w : Memory V P.r (k+1)) (hk : k < d) {u : V} (hu : w.Free u) (p : Protocol ι S)
    (ha : ∀ i, i < B-1 → ⟪u,p.query (p.run (P.reply w) i)⟫ = 0)
    (hl : 0 ≤ ⟪u,p.query (p.run (P.reply w) (B-1))⟫)
    {g : V → ℝ} (hg : Fits (w.push hk hu) (P.h k) (P.p k) g) (j : ℕ) :
    p.run (P.join w u g) (B+j) = (P.suffix w u p B).run g j := by
  induction j with
  | zero =>
    refine replay p _ (P.tilt w u) fun i hi => P.join_last w hk hu hg ?_
    rw [replay p _ (P.reply w) (B := i)
      (fun l h => P.tilt_reply w hk hu (ha l (by omega)))]
    by_cases h : i = B-1
    · rwa [h]
    exact (ha i (by omega)).ge
  | succ j ih =>
    rw [show B + j.succ = (B+j)+1 by omega, Protocol.run, ih, Protocol.run]
    rfl

private theorem last_block (w : Memory V P.r 0) (p : Protocol ι S)
    (hq : 0 < q) (hc : min m d + T + q ≤ Fintype.card ι) :
    ∃ (f : V → ℝ) (z : V), Fits w (P.h 0) (P.p 0) f ∧ P.Near w q z ∧
      f z ≤ -P.gain ∧ 0 ≤ f (p.output (p.run f T)) := by
  let g : V → ℝ := fun _ => 0
  obtain ⟨u, hu, hv, ha, h⟩ := choose_axis w (fun i => p.query (p.run g i))
    (p.output (p.run g T)) hq hc
  obtain ⟨hf, hz, hl⟩ := P.terminal w hu hv
  have hist : p.run (fun y => ⟪u,y⟫) T = p.run g T := replay p _ _ ha
  refine ⟨_, _, hf, hz, hl, ?_⟩
  rw [hist]
  exact h

/-- Cumulative block boundaries C. The last block can include the final output.
A short history only consumes as much of the schedule as it needs. -/
theorem history (C : ℕ → ℕ) (hq : 0 < q)
    (hc : ∀ j, j ≤ d → C j < C (j+1) ∧
      min m j + (C (j+1)-C j) + q ≤ Fintype.card ι + 1)
    (p : Protocol ι S) (a : Memory V P.r k) (hk : k ≤ d)
    (ht : T + C (d-k) < C (d+1)) :
    ∃ (f : V → ℝ) (z : V), Fits a (P.h k) (P.p k) f ∧ P.Near a q z ∧
      f z ≤ -P.gain ∧ 0 ≤ f (p.output (p.run f T)) := by
  induction k generalizing T p with
  | zero =>
    rw [Nat.sub_zero] at ht
    have := hc d le_rfl
    exact P.last_block a p hq (by omega)
  | succ k ih =>
    let i := d-(k+1)
    let B := min T (C (i+1) - C i)
    have hi : i+1 = d-k := by dsimp [i]; omega
    have hf := hc i (by dsimp [i]; omega)
    have hstrict : C (d-k) < C (d+1) := by
      have haux (l : ℕ) (hl : l ≤ d) : C (d-l) < C (d+1) := by
        induction l with
        | zero => exact (hc _ le_rfl).1
        | succ l h =>
          have hh := (hc (d-(l+1)) (by omega)).1
          rw [show d-(l+1)+1 = d-l by omega] at hh
          exact hh.trans (h (by omega))
      exact haux k (by omega)
    let x := fun j => p.query (p.run (P.reply a) j)
    have hsize : min m (d-(k+1)) + (B-1) + q ≤ Fintype.card ι := by
      change min m i + (B-1) + q ≤ _
      dsimp [B]
      omega
    obtain ⟨u, hu, hv, ha, hlast⟩ := choose_axis a x (x (B-1)) hq hsize
    obtain ⟨g, z, hg, hz, hl, hy⟩ := ih (T := T-B)
      (P.suffix a u p B) (a.push hk hu) (by omega) (by
        change T + C i < C (d+1) at ht
        dsimp [B]
        rw [hi]
        omega)
    refine ⟨_, _, P.join_fits a hk hu hg, P.shift_near hk hu hv hz,
      P.join_low hk hu hz hl, ?_⟩
    have hh := P.suffix_run a hk hu p (B := B) ha hlast hg (T-B)
    rw [Nat.add_sub_of_le (min_le_left _ _ : B ≤ T)] at hh
    rw [hh]
    exact hy.trans (le_max_right _ _)

end Plan

end ValueAdversary.Orthogonal

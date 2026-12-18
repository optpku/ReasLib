/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Orthogonal.LastCenter

/-!
# Realizing a complete history with the pinned upper bound

At most seven of the previous centers can impose independent conditions.
All queries except the last in a block use the common response.
Choosing the sign of the new direction handles the last query.
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Orthogonal.Centers

open scoped RealInnerProductSpace


variable {ι : Type*} [Fintype ι] {d k B T : ℕ} {S : Type*}

local notation "V" => EuclideanSpace ℝ ι

namespace Trace

private theorem choose_axis (w : Trace V d k) (x : ℕ → V) (z : V)
    (hc : min 7 (d-k) + B + 1 ≤ Fintype.card ι) :
    ∃ u : V, w.Free u ∧ (∀ j, j < B → ⟪u,x j⟫ = 0) ∧ 0 ≤ ⟪u,z⟫ := by
  let a : Fin (min 7 (d-k)) ⊕ Fin B → V := Sum.elim (fun i => w.c (i.val+1)) (fun j => x j.val)
  obtain ⟨u, hu, _, ha⟩ := flat_unit a (show 0 < 1 by decide) (by simpa using hc)
  have hm : w.Free u := by
    refine ⟨hu, fun i hi => ?_⟩
    induction i with
    | zero => rw [w.zero, inner_zero_right]
    | succ i ih =>
      by_cases h : i < d-k
      · exact (real_inner_comm _ _).trans (ha (.inl ⟨i,lt_min hi h⟩))
      rw [w.past i (by omega)]
      exact ih (by omega)
  have hx (j : ℕ) (hj : j < B) : ⟪u,x j⟫ = 0 :=
    (real_inner_comm _ _).trans (ha (.inr ⟨j,hj⟩))
  rcases le_total 0 ⟪u,z⟫ with h|h
  · exact ⟨u,hm,hx,h⟩
  exact ⟨-u,⟨by rw [norm_neg,hu], fun i hi => by rw [inner_neg_left, hm.2 i hi, neg_zero]⟩,
    fun j hj => by rw [inner_neg_left, hx j hj, neg_zero], by rwa [inner_neg_left, neg_nonneg]⟩

omit [Fintype ι] in
private theorem replay (p : Protocol ι S) (f g : V → ℝ)
    (h : ∀ i, i < B → f (p.query (p.run g i)) = g (p.query (p.run g i))) :
    p.run f B = p.run g B := by
  induction B with
  | zero => rfl
  | succ B ih =>
    rw [Protocol.run, Protocol.run, ih (fun i hi => h i (by omega)), h B (by omega)]

/-- A protocol for the suffix, seen from the new center. -/
def suffix (w : Trace V d (k+1)) (u : V) (a : Protocol ι S) (B : ℕ) : Protocol ι S where
  initial := a.run (w.tilt u) B
  query t := a.query t + s (k+1) • u
  advance t y := a.advance t (max (w.tilt u (a.query t)) y)
  output t := a.output t + s (k+1) • u

theorem suffix_run (w : Trace V d (k+1)) (hk : k < d) {u : V} (hu : w.Free u) (a : Protocol ι S)
    (ha : ∀ i, i < B-1 → ⟪u,a.query (a.run (w.reply) i)⟫ = 0)
    (hl : 0 ≤ ⟪u,a.query (a.run (w.reply) (B-1))⟫)
    {g : V → ℝ} (hg : Fits (w.push hk hu) (p k) g) (j : ℕ) :
    a.run (w.join u g) (B+j) = (w.suffix u a B).run g j := by
  induction j with
  | zero =>
    refine replay a _ (w.tilt u) fun i hi => w.join_last hk hu hg ?_
    rw [replay a _ (w.reply) (B := i)
      (fun l h => w.tilt_reply (ha l (by omega)))]
    by_cases h : i = B-1
    · rwa [h]
    exact (ha i (by omega)).ge
  | succ j ih =>
    rw [show B + j.succ = (B+j)+1 by omega, Protocol.run, ih, Protocol.run]
    rfl

private theorem last_block (w : Trace V d 0) (a : Protocol ι S)
    (hc : min 7 d + T + 1 ≤ Fintype.card ι) :
    ∃ (f : V → ℝ) (z : V), Fits w (p 0) f ∧ w.Near z ∧
      f z ≤ -1 ∧ 0 ≤ f (a.output (a.run f T)) := by
  let g : V → ℝ := fun _ => 0
  obtain ⟨u, hu, ha, h⟩ := choose_axis w (fun i => a.query (a.run g i))
    (a.output (a.run g T)) hc
  obtain ⟨hf, hz, hl⟩ := w.terminal hu
  have hist : a.run (fun y => ⟪u,y⟫) T = a.run g T := replay a _ _ ha
  refine ⟨_, _, hf, hz, hl, ?_⟩
  rw [hist]
  exact h

theorem history (hn : 7 < Fintype.card ι) (a : Protocol ι S)
    (w : Trace V d k) (hk : k ≤ d)
    (ht : T + capacity 7 (Fintype.card ι) (d-k) < capacity 7 (Fintype.card ι) (d+1)) :
    ∃ (f : V → ℝ) (z : V), Fits w (p k) f ∧ w.Near z ∧
      f z ≤ -1 ∧ 0 ≤ f (a.output (a.run f T)) := by
  let C := capacity 7 (Fintype.card ι)
  have hc := capacity_next hn
  have hm : StrictMono C := strictMono_nat_of_lt_succ fun i => (hc i).1
  induction k generalizing T a with
  | zero =>
    rw [Nat.sub_zero] at ht
    have := hc d
    exact last_block w a (by omega)
  | succ k ih =>
    let i := d-(k+1)
    let B := min T (C (i+1) - C i)
    have hi : i+1 = d-k := by dsimp [i]; omega
    have hf : C i < C (i+1) ∧ min 7 i + (C (i+1) - C i) = Fintype.card ι := hc i
    have hstrict : C (d-k) < C (d+1) := hm (by omega)
    let x := fun j => a.query (a.run w.reply j)
    have hsize : min 7 (d-(k+1)) + (B-1) + 1 ≤ Fintype.card ι := by
      change min 7 i + (B-1) + 1 ≤ _
      dsimp [B]
      omega
    obtain ⟨u, hu, ha, hlast⟩ := choose_axis w x (x (B-1)) hsize
    obtain ⟨g, z, hg, hz, hl, hy⟩ := ih (T := T-B)
      (w.suffix u a B) (w.push hk hu) (by omega) (by
        change T + C i < C (d+1) at ht
        change T-B + C (d-k) < C (d+1)
        dsimp [B]
        rw [hi]
        omega)
    refine ⟨_, _, w.join_fits hk hu hg, w.shift_near hk hu hz, w.join_low hk hu hz hl, ?_⟩
    have hh := w.suffix_run hk hu a (B := B) ha hlast hg (T-B)
    rw [Nat.add_sub_of_le (min_le_left _ _ : B ≤ T)] at hh
    rw [hh]
    exact hy.trans (le_max_right _ _)

end Trace

end ValueAdversary.Orthogonal.Centers

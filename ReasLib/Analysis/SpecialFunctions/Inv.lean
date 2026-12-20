/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.OneVariable.Darboux
public import Mathlib.Tactic.FieldSimp

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.Linarith

/-!
# Reciprocal functions on real intervals

On every interval `(0, b)` with `b > 0`, the reciprocal `1 / x` exceeds
arbitrarily large bounds. The shifted reciprocal `1 / (1 + x)` is Riemann
integrable on `[0, b]`, as shown by making the gap between its upper and
lower Darboux sums arbitrarily small.

## References

* Jiří Lebl, *Basic Analysis I: Introduction to Real Analysis*, Sections 3.3 and 5.1.
-/

@[expose] public section

namespace Real

/-- Inversion takes values at least as large as any prescribed real number on every
positive open interval with left endpoint zero. -/
theorem exists_mem_Ioo_inv_ge {b : ℝ} (hb : 0 < b) (M : ℝ) :
    ∃ x ∈ Set.Ioo 0 b, M ≤ x⁻¹ := by
  let d : ℝ := max b⁻¹ M + 1
  have hd_gt : b⁻¹ < d := by
    have := le_max_left b⁻¹ M
    dsimp [d]
    linarith
  have hd_pos : 0 < d := lt_trans (inv_pos.mpr hb) hd_gt
  refine ⟨d⁻¹, ⟨inv_pos.mpr hd_pos, ?_⟩, ?_⟩
  · simpa [one_div] using one_div_lt_one_div_of_lt (inv_pos.mpr hb) hd_gt
  · simp only [inv_inv]
    have := le_max_right b⁻¹ M
    dsimp [d]
    linarith

end Real

open scoped BigOperators

/-- The function sending x to one divided by one plus x is Riemann integrable from zero to every positive real endpoint. -/
lemma reciprocal_integrable_on_interval {b : ℝ} (hb : 0 < b) :
    RiemannIntegrableOn (fun x : ℝ => 1 / (1 + x)) 0 b := by
  classical
  let f : ℝ → ℝ := fun x => 1 / (1 + x)
  have hbound : ∃ M : ℝ, ∀ x ∈ Set.Icc 0 b, |f x| ≤ M := by
    refine ⟨1, ?_⟩
    intro x hx
    have hxnonneg : 0 ≤ x := hx.1
    have hpos : 0 < 1 + x := by linarith
    have hnonneg : 0 ≤ 1 + x := by linarith
    have hfx_nonneg : 0 ≤ f x := by
      dsimp [f]
      exact one_div_nonneg.mpr hnonneg
    have hfx_le : f x ≤ 1 := by
      have hle : (1 : ℝ) ≤ 1 + x := by linarith
      have h := one_div_le_one_div_of_le (by linarith : 0 < (1 : ℝ)) hle
      simpa [f] using h
    simpa [abs_of_nonneg hfx_nonneg] using hfx_le
  have hgap : ∀ ε > 0, ∃ P : IntervalPartition 0 b,
      upperDarbouxSum f P - lowerDarbouxSum f P < ε := by
    intro ε hεpos
    have hb1pos : 0 < b + 1 := by linarith
    have hb2pos : 0 < b ^ 2 := by nlinarith [hb]
    have hpos : 0 < ε * (b + 1) / b ^ 2 := by
      have : 0 < ε * (b + 1) := by nlinarith [hεpos, hb1pos]
      exact div_pos this hb2pos
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) hpos
    let N : ℕ := n + 1
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast (Nat.succ_pos n)
    have hNne : (N : ℝ) ≠ 0 := by
      have hN : (N : ℕ) ≠ 0 := by
        simp [N]
      exact_mod_cast hN
    let P : IntervalPartition 0 b :=
      { n := N
        points := fun i : Fin (N + 1) => (i : ℝ) * (b / (N : ℝ))
        mono := by
          refine Fin.strictMono_iff_lt_succ.2 ?_
          intro i
          have hi : (i : ℝ) < (i.succ : ℝ) := by
            exact_mod_cast (Fin.castSucc_lt_succ (i := i))
          have hbNpos : 0 < b / (N : ℝ) := by
            exact div_pos hb hNpos
          have := mul_lt_mul_of_pos_right hi hbNpos
          simpa using this
        left_eq := by
          simp
        right_eq := by
          field_simp }
    have hdelta : ∀ i : Fin P.n, P.delta i = b / (N : ℝ) := by
      intro i
      have :
          ((i : ℝ) + 1) * (b / (N : ℝ)) - (i : ℝ) * (b / (N : ℝ)) = b / (N : ℝ) := by
        ring
      simpa [IntervalPartition.delta, P, Nat.cast_add, Nat.cast_one, add_comm, add_left_comm,
        add_assoc] using this
    have hsum_le :
        ∑ i : Fin P.n, (upperTag f P i - lowerTag f P i) ≤
          f (P.points 0) - f (P.points (Fin.last P.n)) := by
      have hterm_le :
          ∀ i : Fin P.n,
            upperTag f P i - lowerTag f P i ≤
              f (P.points (Fin.castSucc i)) - f (P.points i.succ) := by
        intro i
        set left := P.points (Fin.castSucc i)
        set right := P.points i.succ
        have hleft_le : left ≤ right := by
          have hlt : left < right := P.mono (Fin.castSucc_lt_succ (i := i))
          exact le_of_lt hlt
        have hleft_nonneg : 0 ≤ left := by
          have hmono : Monotone P.points := P.mono.monotone
          have h0 : P.points 0 ≤ left := hmono (Fin.zero_le _)
          simpa [left, P.left_eq] using h0
        have hnonempty : (f '' Set.Icc left right).Nonempty := by
          refine ⟨f right, ?_⟩
          refine ⟨right, ?_, rfl⟩
          exact ⟨hleft_le, le_rfl⟩
        have hupper : upperTag f P i ≤ f left := by
          refine csSup_le hnonempty ?_
          intro y hy
          rcases hy with ⟨x, hx, rfl⟩
          have hxle : left ≤ x := hx.1
          have hpos : 0 < 1 + left := by linarith [hleft_nonneg]
          have hle : 1 + left ≤ 1 + x := by linarith [hxle]
          have h := one_div_le_one_div_of_le hpos hle
          simpa [f, left] using h
        have hlower : f right ≤ lowerTag f P i := by
          refine le_csInf hnonempty ?_
          intro y hy
          rcases hy with ⟨x, hx, rfl⟩
          have hxle : x ≤ right := hx.2
          have hxnonneg : 0 ≤ x := le_trans hleft_nonneg hx.1
          have hpos : 0 < 1 + x := by linarith [hxnonneg]
          have hle : 1 + x ≤ 1 + right := by linarith [hxle]
          have h := one_div_le_one_div_of_le hpos hle
          simpa [f, right] using h
        linarith
      have hsum1 :
          ∑ i : Fin P.n, (upperTag f P i - lowerTag f P i) ≤
            ∑ i : Fin P.n, (f (P.points (Fin.castSucc i)) - f (P.points i.succ)) := by
        refine Finset.sum_le_sum ?_
        intro i hi
        exact hterm_le i
      have sum_succ_sub_castSucc : ∀ {n : ℕ} (g : Fin (n + 1) → ℝ),
          (∑ i : Fin n, (g i.succ - g (Fin.castSucc i))) = g (Fin.last n) - g 0 := by
        intro n g
        induction n with
        | zero =>
            simp
        | succ n ih =>
            have hsum :=
              (Fin.sum_univ_succ (f := fun i : Fin (n + 1) => (g i.succ - g (Fin.castSucc i))))
            have hih :
                (∑ i : Fin n, (g (i.succ).succ - g (Fin.castSucc (i.succ)))) =
                    g (Fin.last (n + 1)) - g 1 := by
              simpa using (ih (g := fun j : Fin (n + 1) => g j.succ))
            calc
              (∑ i : Fin (n + 1), (g i.succ - g (Fin.castSucc i)))
                  = (g (Fin.succ 0) - g (Fin.castSucc 0)) +
                      ∑ i : Fin n, (g (i.succ).succ - g (Fin.castSucc (i.succ))) := hsum
              _ = (g (Fin.succ 0) - g (Fin.castSucc 0)) +
                    (g (Fin.last (n + 1)) - g 1) := by
                      rw [hih]
              _ = (g 1 - g 0) + (g (Fin.last (n + 1)) - g 1) := by
                      simp
              _ = g (Fin.last (n + 1)) - g 0 := by ring
      have htelesc :
          ∑ i : Fin P.n, (f (P.points (Fin.castSucc i)) - f (P.points i.succ)) =
            f (P.points 0) - f (P.points (Fin.last P.n)) := by
        let g : Fin (P.n + 1) → ℝ := fun j => f (P.points j)
        have hsum := sum_succ_sub_castSucc (g := g)
        have hsum' :
            ∑ i : Fin P.n, (g (Fin.castSucc i) - g i.succ) =
              g 0 - g (Fin.last P.n) := by
          calc
            ∑ i : Fin P.n, (g (Fin.castSucc i) - g i.succ)
                = ∑ i : Fin P.n, -(g i.succ - g (Fin.castSucc i)) := by
                    refine Finset.sum_congr rfl ?_
                    intro i hi
                    ring
            _ = -(∑ i : Fin P.n, (g i.succ - g (Fin.castSucc i))) := by
                    simp
            _ = -(g (Fin.last P.n) - g 0) := by
                    simp [hsum]
            _ = g 0 - g (Fin.last P.n) := by ring
        simpa [g] using hsum'
      calc
        ∑ i : Fin P.n, (upperTag f P i - lowerTag f P i)
            ≤ ∑ i : Fin P.n, (f (P.points (Fin.castSucc i)) - f (P.points i.succ)) := hsum1
        _ = f (P.points 0) - f (P.points (Fin.last P.n)) := htelesc
    have hsum_le' :
        ∑ i : Fin P.n, (upperTag f P i - lowerTag f P i) ≤ f 0 - f b := by
      simpa [P.left_eq, P.right_eq, Fin.last] using hsum_le
    have hgap_le :
        upperDarbouxSum f P - lowerDarbouxSum f P ≤ (b / (N : ℝ)) * (f 0 - f b) := by
      have hbNnonneg : 0 ≤ b / (N : ℝ) := by
        exact div_nonneg (le_of_lt hb) (le_of_lt hNpos)
      calc
        upperDarbouxSum f P - lowerDarbouxSum f P
            = ∑ i : Fin P.n, (upperTag f P i * P.delta i - lowerTag f P i * P.delta i) := by
                simp [upperDarbouxSum, lowerDarbouxSum, Finset.sum_sub_distrib]
        _ = ∑ i : Fin P.n, (upperTag f P i - lowerTag f P i) * P.delta i := by
                refine Finset.sum_congr rfl ?_
                intro i hi
                ring
        _ = ∑ i : Fin P.n, (upperTag f P i - lowerTag f P i) * (b / (N : ℝ)) := by
                simp [hdelta]
        _ = (∑ i : Fin P.n, (upperTag f P i - lowerTag f P i)) * (b / (N : ℝ)) := by
                rw [Finset.sum_mul]
        _ = (b / (N : ℝ)) * (∑ i : Fin P.n, (upperTag f P i - lowerTag f P i)) := by
                ring
        _ ≤ (b / (N : ℝ)) * (f 0 - f b) := by
                exact mul_le_mul_of_nonneg_left hsum_le' hbNnonneg
    have hcalc :
        (b / (N : ℝ)) * (f 0 - f b) = b ^ 2 / ((N : ℝ) * (b + 1)) := by
      have hb1ne : (b + 1 : ℝ) ≠ 0 := by linarith
      simp [f]
      field_simp [hNne, hb1ne]
      ring_nf
    have hgap_le' :
        upperDarbouxSum f P - lowerDarbouxSum f P ≤
          b ^ 2 / ((N : ℝ) * (b + 1)) := by
      simpa [hcalc] using hgap_le
    have hlt : b ^ 2 / ((N : ℝ) * (b + 1)) < ε := by
      have hNne : (N : ℝ) ≠ 0 := by
        have hN : (N : ℕ) ≠ 0 := by
          simp [N]
        exact_mod_cast hN
      have hb2ne : (b ^ 2 : ℝ) ≠ 0 := by nlinarith [hb]
      have h' : b ^ 2 < ε * (b + 1) * (N : ℝ) := by
        have h := hn
        field_simp [hNne, hb2ne] at h
        simpa [N, mul_comm, mul_left_comm, mul_assoc] using h
      have h'' : b ^ 2 < ε * ((N : ℝ) * (b + 1)) := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using h'
      exact
        (div_lt_iff₀ (mul_pos hNpos hb1pos)).2 h''
    refine ⟨P, lt_of_le_of_lt hgap_le' hlt⟩
  have hf : RiemannIntegrableOn f 0 b :=
    riemannIntegrable_of_upper_lower_gap (f := f) (a := 0) (b := b) hbound hgap
  simpa [f] using hf


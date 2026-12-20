/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polyhedral.Function.MaxAffine

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xinyi Guo, Siyuan Shao, Zaiwen Wen
-/

/-!
# Polyhedral coordinate norms

The sum of absolute coordinate values is the maximum of all signed sums
of the coordinates. The supremum of the absolute coordinate values is
the supremum of the signed individual coordinates, with value zero in
dimension zero. These finite representations prove polyhedral convexity
of the coordinate ℓ¹ and ℓ∞ norms.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 19.
-/

public section

open scoped BigOperators

namespace PolyhedralConvexFunction

/-- Every signed sum is bounded above by the `ℓ¹` value. -/
private lemma signedSum_le_absSum
    {n : ℕ} (x : Fin n → ℝ) (σ : Fin n → Bool) :
    (∑ j, x j * (if σ j then (1 : ℝ) else -1)) ≤ ∑ j, |x j| := by
  refine Finset.sum_le_sum ?_
  intro j hj
  by_cases hσ : σ j
  · simp [hσ, le_abs_self]
  · simp [hσ, neg_le_abs]

/-- Choosing coordinate-wise signs attains the `ℓ¹` value. -/
private lemma exists_signedSum_eq_absSum
    {n : ℕ} (x : Fin n → ℝ) :
    ∃ σ : Fin n → Bool,
      (∑ j, x j * (if σ j then (1 : ℝ) else -1)) = ∑ j, |x j| := by
  let σ : Fin n → Bool := fun j => if 0 ≤ x j then true else false
  refine ⟨σ, ?_⟩
  refine Finset.sum_congr rfl ?_
  intro j hj
  by_cases hxj : 0 ≤ x j
  · simp [σ, hxj, abs_of_nonneg hxj]
  · have hxj' : x j < 0 := lt_of_not_ge hxj
    simp [σ, hxj, abs_of_neg hxj']

/-- The supremum over all signed linear forms equals `∑ |x i|`. -/
private lemma sSup_signedSums_eq_absSum
    {n : ℕ} (x : Fin n → ℝ) :
    sSup {r : ℝ | ∃ σ : Fin n → Bool,
      r = (∑ j, x j * (if σ j then (1 : ℝ) else -1))} = ∑ j, |x j| := by
  let T : Set ℝ :=
    {r : ℝ | ∃ σ : Fin n → Bool,
      r = (∑ j, x j * (if σ j then (1 : ℝ) else -1))}
  let σ0 : Fin n → Bool := fun _ => true
  have hσ0_mem :
      (∑ j, x j * (if σ0 j then (1 : ℝ) else -1)) ∈ T := by
    refine ⟨σ0, rfl⟩
  have hT_nonempty : T.Nonempty := ⟨_, hσ0_mem⟩
  have hT_bddAbove : BddAbove T := by
    refine ⟨∑ j, |x j|, ?_⟩
    intro r hr
    rcases hr with ⟨σ, rfl⟩
    exact signedSum_le_absSum (x := x) (σ := σ)
  have hsSup_le : sSup T ≤ ∑ j, |x j| := by
    refine csSup_le hT_nonempty ?_
    intro r hr
    rcases hr with ⟨σ, rfl⟩
    exact signedSum_le_absSum (x := x) (σ := σ)
  rcases exists_signedSum_eq_absSum (x := x) with ⟨σmax, hσmax⟩
  have hmax_mem : (∑ j, |x j|) ∈ T := by
    exact ⟨σmax, hσmax.symm⟩
  have hle_sSup : (∑ j, |x j|) ≤ sSup T := le_csSup hT_bddAbove hmax_mem
  have hEq : sSup T = ∑ j, |x j| := le_antisymm hsSup_le hle_sSup
  simpa [T] using hEq

/-- The function `f(x) = |ξ₁| + ··· + |ξₙ|` on `ℝ^n` is polyhedral convex,
since it is the pointwise supremum of the `2^n` linear functions
`x ↦ ε₁ ξ₁ + ··· + εₙ ξₙ` with `εⱼ ∈ {+1, -1}`. -/
theorem isPolyhedral_absSum (n : ℕ) :
    IsPolyhedralConvexFunction n (fun x => ((∑ i, |x i| : ℝ) : EReal)) := by
  let m : ℕ := Fintype.card (Fin n → Bool)
  let k : ℕ := m
  let e : (Fin n → Bool) ≃ Fin m := Fintype.equivFin (Fin n → Bool)
  let b : Fin m → Fin n → ℝ := fun i j => if (e.symm i) j then (1 : ℝ) else -1
  let β : Fin m → ℝ := fun _ => 0
  let f : (Fin n → ℝ) → EReal := fun x => ((∑ i, |x i| : ℝ) : EReal)
  have hk : k ≤ m := by
    simp [k]
  have hrepr :
      f =
        fun x =>
          ((sSup {r : ℝ |
              ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
            extendedIndicator
              (C := {y | ∀ i : Fin m, k ≤ (i : ℕ) →
                (∑ j, y j * b i j) ≤ β i})
              x := by
    funext x
    have hSetEq :
        {r : ℝ |
            ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} =
          {r : ℝ | ∃ σ : Fin n → Bool,
            r = (∑ j, x j * (if σ j then (1 : ℝ) else -1))} := by
      ext r
      constructor
      · intro hr
        rcases hr with ⟨i, hi, hrEq⟩
        have hvalue :
            (∑ j, x j * b i j) - β i =
              (∑ j, x j * (if (e.symm i) j then (1 : ℝ) else -1)) := by
          simp [b, β]
        have hrEq' :
            r = (∑ j, x j * (if (e.symm i) j then (1 : ℝ) else -1)) := by
          calc
            r = (∑ j, x j * b i j) - β i := hrEq
            _ = (∑ j, x j * (if (e.symm i) j then (1 : ℝ) else -1)) := hvalue
        exact ⟨e.symm i, hrEq'⟩
      · intro hr
        rcases hr with ⟨σ, hrEq⟩
        have hi : ((e σ : Fin m) : ℕ) < k := by
          have hi_lt_m : ((e σ : Fin m) : ℕ) < m := (e σ).is_lt
          simpa [k] using hi_lt_m
        have hvalue :
            (∑ j, x j * (if σ j then (1 : ℝ) else -1)) =
              (∑ j, x j * b (e σ) j) - β (e σ) := by
          simp [b, β]
        have hrEq' : r = (∑ j, x j * b (e σ) j) - β (e σ) := by
          calc
            r = (∑ j, x j * (if σ j then (1 : ℝ) else -1)) := hrEq
            _ = (∑ j, x j * b (e σ) j) - β (e σ) := hvalue
        exact ⟨e σ, hi, hrEq'⟩
    have hsSup_eq :
        sSup {r : ℝ |
          ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} =
          ∑ j, |x j| := by
      calc
        sSup {r : ℝ |
          ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i}
            = sSup {r : ℝ | ∃ σ : Fin n → Bool,
                r = (∑ j, x j * (if σ j then (1 : ℝ) else -1))} := by
              simp [hSetEq]
        _ = ∑ j, |x j| :=
            sSup_signedSums_eq_absSum (x := x)
    have hConstraint :
        x ∈
          {y | ∀ i : Fin m, k ≤ (i : ℕ) →
            (∑ j, y j * b i j) ≤ β i} := by
      intro i hik
      have hikm : m ≤ (i : ℕ) := by
        simpa [k] using hik
      have hnot : ¬ m ≤ (i : ℕ) := Nat.not_le_of_lt i.is_lt
      exact False.elim (hnot hikm)
    have hIndicator :
        extendedIndicator
          (C := {y | ∀ i : Fin m, k ≤ (i : ℕ) →
            (∑ j, y j * b i j) ≤ β i}) x = (0 : EReal) := by
      simp [extendedIndicator, hConstraint]
    calc
      f x = ((∑ j, |x j| : ℝ) : EReal) := by
        simp [f]
      _ =
          ((sSup {r : ℝ |
              ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) := by
            simp [hsSup_eq]
      _ =
          ((sSup {r : ℝ |
              ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
            (0 : EReal) := by
              simp
      _ =
          ((sSup {r : ℝ |
              ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
            extendedIndicator
              (C := {y | ∀ i : Fin m, k ≤ (i : ℕ) →
                (∑ j, y j * b i j) ≤ β i})
              x := by
                simp [hIndicator]
  have hpoly_nonbot :
      IsPolyhedralConvexFunction n f ∧
        (∀ x : Fin n → ℝ, f x ≠ (⊥ : EReal)) :=
    (iff_maxAffine_add_extendedIndicator n f).2 ⟨k, m, b, β, hk, hrepr⟩
  have hpoly : IsPolyhedralConvexFunction n f := hpoly_nonbot.1
  simpa [f] using hpoly

/-- The Tchebycheff (supremum) norm `f : ℝ^n → ℝ` defined by
`f(x) = max {|ξ₁|, …, |ξₙ|}` (with `x = (ξ₁, …, ξₙ)`) is polyhedral convex, since it is the
pointwise supremum of the `2n` linear functions `x ↦ ε_j ξ_j` with
`ε_j ∈ {+1, -1}` for `j = 1, …, n`. In dimension zero the real supremum is zero. -/
theorem isPolyhedral_coordinateSupNorm (n : ℕ) :
    IsPolyhedralConvexFunction n
      (fun x => ((sSup {r : ℝ | ∃ i : Fin n, r = |x i|} : ℝ) : EReal)) := by
  let m : ℕ := Fintype.card (Fin n × Bool)
  let k : ℕ := m
  let e : (Fin n × Bool) ≃ Fin m := Fintype.equivFin (Fin n × Bool)
  let b : Fin m → Fin n → ℝ :=
    fun i j =>
      if j = (e.symm i).1 then (if (e.symm i).2 then (1 : ℝ) else -1) else 0
  let β : Fin m → ℝ := fun _ => 0
  let f : (Fin n → ℝ) → EReal :=
    fun x => ((sSup {r : ℝ | ∃ i : Fin n, r = |x i|} : ℝ) : EReal)
  have hk : k ≤ m := by
    simp [k]
  have hrepr :
      f =
        fun x =>
          ((sSup {r : ℝ |
              ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
            extendedIndicator
              (C := {y | ∀ i : Fin m, k ≤ (i : ℕ) →
                (∑ j, y j * b i j) ≤ β i})
              x := by
    funext x
    have hsSup_signed_eq_abs :
        sSup {r : ℝ | ∃ p : Fin n × Bool,
          r = x p.1 * (if p.2 then (1 : ℝ) else -1)} =
          sSup {r : ℝ | ∃ i : Fin n, r = |x i|} := by
      by_cases hn : n = 0
      · subst hn
        simp
      · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
        let i0 : Fin n := ⟨0, hn_pos⟩
        let S : Set ℝ :=
          {r : ℝ | ∃ p : Fin n × Bool, r = x p.1 * (if p.2 then (1 : ℝ) else -1)}
        let A : Set ℝ := {r : ℝ | ∃ i : Fin n, r = |x i|}
        have hS_nonempty : S.Nonempty := by
          refine ⟨x i0, ?_⟩
          refine ⟨(i0, true), ?_⟩
          simp [S]
        have hA_nonempty : A.Nonempty := by
          refine ⟨|x i0|, ?_⟩
          refine ⟨i0, rfl⟩
        have hS_finite : S.Finite := by
          refine
            (Set.finite_range
              (fun p : Fin n × Bool => x p.1 * (if p.2 then (1 : ℝ) else -1))).subset ?_
          intro r hr
          rcases hr with ⟨p, hp⟩
          refine ⟨p, hp.symm⟩
        have hA_finite : A.Finite := by
          refine (Set.finite_range (fun i : Fin n => |x i|)).subset ?_
          intro r hr
          rcases hr with ⟨i, hi⟩
          refine ⟨i, hi.symm⟩
        have hS_bddAbove : BddAbove S := hS_finite.bddAbove
        have hA_bddAbove : BddAbove A := hA_finite.bddAbove
        have hsSup_S_le_A : sSup S ≤ sSup A := by
          refine csSup_le hS_nonempty ?_
          intro r hr
          rcases hr with ⟨p, rfl⟩
          have hle_abs :
              x p.1 * (if p.2 then (1 : ℝ) else -1) ≤ |x p.1| := by
            cases hsign : p.2
            · simp [hsign, neg_le_abs]
            · simp [hsign, le_abs_self]
          have hmemA : |x p.1| ∈ A := by
            refine ⟨p.1, rfl⟩
          exact le_trans hle_abs (le_csSup hA_bddAbove hmemA)
        have hsSup_A_le_S : sSup A ≤ sSup S := by
          refine csSup_le hA_nonempty ?_
          intro r hr
          rcases hr with ⟨i, rfl⟩
          by_cases hxi : 0 ≤ x i
          · have hmemS : x i ∈ S := by
              refine ⟨(i, true), ?_⟩
              simp [S]
            calc
              |x i| = x i := abs_of_nonneg hxi
              _ ≤ sSup S := le_csSup hS_bddAbove hmemS
          · have hxi_lt : x i < 0 := lt_of_not_ge hxi
            have hmemSneg : -x i ∈ S := by
              refine ⟨(i, false), ?_⟩
              simp [S]
            calc
              |x i| = -x i := abs_of_neg hxi_lt
              _ ≤ sSup S := le_csSup hS_bddAbove hmemSneg
        have hEq : sSup S = sSup A := le_antisymm hsSup_S_le_A hsSup_A_le_S
        simpa [S, A] using hEq
    have hSetEq :
        {r : ℝ |
            ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} =
          {r : ℝ | ∃ p : Fin n × Bool,
            r = x p.1 * (if p.2 then (1 : ℝ) else -1)} := by
      ext r
      constructor
      · intro hr
        rcases hr with ⟨i, hi, hrEq⟩
        have hvalue :
            (∑ j, x j * b i j) - β i =
              x (e.symm i).1 * (if (e.symm i).2 then (1 : ℝ) else -1) := by
          simp [b, β]
        have hrEq' :
            r = x (e.symm i).1 * (if (e.symm i).2 then (1 : ℝ) else -1) := by
          calc
            r = (∑ j, x j * b i j) - β i := hrEq
            _ = x (e.symm i).1 * (if (e.symm i).2 then (1 : ℝ) else -1) := hvalue
        exact ⟨e.symm i, hrEq'⟩
      · intro hr
        rcases hr with ⟨p, hrEq⟩
        have hi : ((e p : Fin m) : ℕ) < k := by
          have hi_lt_m : ((e p : Fin m) : ℕ) < m := (e p).is_lt
          simpa [k] using hi_lt_m
        have hvalue :
            (∑ j, x j * b (e p) j) - β (e p) =
              x p.1 * (if p.2 then (1 : ℝ) else -1) := by
          simp [b, β]
        have hrEq' : r = (∑ j, x j * b (e p) j) - β (e p) := by
          calc
            r = x p.1 * (if p.2 then (1 : ℝ) else -1) := hrEq
            _ = (∑ j, x j * b (e p) j) - β (e p) := hvalue.symm
        exact ⟨e p, hi, hrEq'⟩
    have hsSup_eq :
        sSup {r : ℝ |
          ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} =
          sSup {r : ℝ | ∃ i : Fin n, r = |x i|} := by
      calc
        sSup {r : ℝ |
          ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i}
            = sSup {r : ℝ | ∃ p : Fin n × Bool,
                r = x p.1 * (if p.2 then (1 : ℝ) else -1)} := by
              simp [hSetEq]
        _ = sSup {r : ℝ | ∃ i : Fin n, r = |x i|} := hsSup_signed_eq_abs
    have hConstraint :
        x ∈
          {y | ∀ i : Fin m, k ≤ (i : ℕ) →
            (∑ j, y j * b i j) ≤ β i} := by
      intro i hik
      have hikm : m ≤ (i : ℕ) := by
        simpa [k] using hik
      have hnot : ¬ m ≤ (i : ℕ) := Nat.not_le_of_lt i.is_lt
      exact False.elim (hnot hikm)
    have hIndicator :
        extendedIndicator
          (C := {y | ∀ i : Fin m, k ≤ (i : ℕ) →
            (∑ j, y j * b i j) ≤ β i}) x = (0 : EReal) := by
      simp [extendedIndicator, hConstraint]
    calc
      f x = ((sSup {r : ℝ | ∃ i : Fin n, r = |x i|} : ℝ) : EReal) := by
        simp [f]
      _ =
          ((sSup {r : ℝ |
              ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) := by
            simp [hsSup_eq]
      _ =
          ((sSup {r : ℝ |
              ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
            (0 : EReal) := by
              simp
      _ =
          ((sSup {r : ℝ |
              ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
            extendedIndicator
              (C := {y | ∀ i : Fin m, k ≤ (i : ℕ) →
                (∑ j, y j * b i j) ≤ β i})
              x := by
                simp [hIndicator]
  have hpoly_nonbot :
      IsPolyhedralConvexFunction n f ∧
        (∀ x : Fin n → ℝ, f x ≠ (⊥ : EReal)) :=
    (iff_maxAffine_add_extendedIndicator n f).2 ⟨k, m, b, β, hk, hrepr⟩
  have hpoly : IsPolyhedralConvexFunction n f := hpoly_nonbot.1
  simpa [f] using hpoly

end PolyhedralConvexFunction

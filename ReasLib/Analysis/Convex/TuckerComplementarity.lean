/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.IntervalBoxSeparation
public import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Tucker complementarity for subspaces

For a subspace of a finite real coordinate space and its orthogonal
complement, there are nonnegative vectors with disjoint supports that
together cover all coordinates. The two supports are uniquely determined by
the subspace. The existence argument starts with a nonnegative vector of
maximal support and uses interval-box separation to find its orthogonal
partner.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 22.
-/

open scoped BigOperators

public section

/-- Two vectors in `ℝ^N` form a Tucker complementarity pair if they are both nonnegative and,
for each coordinate, exactly one of them is strictly positive while the other is zero. -/
@[expose] def IsTuckerComplementarityPair {N : ℕ} (z zStar : Fin N → ℝ) : Prop :=
  0 ≤ z ∧ 0 ≤ zStar ∧
    ∀ i, (0 < z i ∧ zStar i = 0) ∨ (z i = 0 ∧ 0 < zStar i)

/-- Every nonnegative vector in `L` has support cardinality at most
`N`, so one can choose a nonnegative vector of `L` with maximal support size. -/
private lemma exists_nonnegative_support_card_maximal
    {N : ℕ} (L : Submodule ℝ (Fin N → ℝ)) :
    ∃ z : Fin N → ℝ, z ∈ L ∧ 0 ≤ z ∧
      ∀ w : Fin N → ℝ, w ∈ L → 0 ≤ w →
        (Function.support w).ncard ≤ (Function.support z).ncard := by
  classical
  let P : ℕ → Prop := fun n =>
    ∃ z : Fin N → ℝ, z ∈ L ∧ 0 ≤ z ∧ (Function.support z).ncard = n
  have hP0 : P 0 := by
    -- The zero vector provides a nonnegative witness, so the maximizing predicate is nonempty.
    refine ⟨0, L.zero_mem, ?_, ?_⟩
    · intro i
      simp
    · simp [Function.support]
  let m : ℕ := Nat.findGreatest P N
  have hmP : P m := by
    -- `findGreatest` returns an actually realized support size because `0` is realized.
    exact Nat.findGreatest_spec (show 0 ≤ N by exact Nat.zero_le _) hP0
  rcases hmP with ⟨z, hzL, hzNonneg, hzCard⟩
  refine ⟨z, hzL, hzNonneg, ?_⟩
  intro w hwL hwNonneg
  have hwLeN : (Function.support w).ncard ≤ N := by
    -- The support sits inside `Fin N`, so its finite cardinality is bounded by `N`.
    have hsubset : Function.support w ⊆ (Set.univ : Set (Fin N)) := by
      intro i hi
      simp
    simpa using Set.ncard_le_ncard hsubset
  have hwP : P (Function.support w).ncard := by
    exact ⟨w, hwL, hwNonneg, rfl⟩
  have hwLeM : (Function.support w).ncard ≤ m := Nat.le_findGreatest hwLeN hwP
  simpa [m, hzCard] using hwLeM

/-- A positive separator for the support-pinned interval family is
coordinatewise nonnegative off the pinned support and strictly positive somewhere there. -/
private lemma offSupport_sign_of_pinned_box_separator
    {N : ℕ} {S : Set (Fin N)} [DecidablePred fun i => i ∈ S] {y : Fin N → ℝ}
    (hSep :
      ∀ w : Fin N → ℝ,
        (∀ i, w i ∈ (if i ∈ S then ({0} : Set ℝ) else Set.Ioi (0 : ℝ))) →
          0 < dotProduct y w) :
    (∀ i, i ∉ S → 0 ≤ y i) ∧ ∃ j, j ∉ S ∧ 0 < y j := by
  classical
  have hOffNonneg : ∀ i, i ∉ S → 0 ≤ y i := by
    intro i hiS
    by_contra hyiNeg
    let c : ℝ :=
      Finset.sum (Finset.univ.erase i) (fun k : Fin N => y k * (if k ∈ S then 0 else 1))
    let t : ℝ := (|c| + 1) / (-y i)
    let w : Fin N → ℝ := fun k => if k ∈ S then 0 else if k = i then t else 1
    have hyiNeg' : y i < 0 := lt_of_not_ge hyiNeg
    have hyiPos : 0 < -y i := by linarith
    have htiPos : 0 < t := by
      -- The chosen scale is positive because the denominator is `-y i > 0`.
      have hnumPos : 0 < |c| + 1 := by nlinarith [abs_nonneg c]
      exact div_pos hnumPos hyiPos
    have hwMem :
        ∀ k, w k ∈ (if k ∈ S then ({0} : Set ℝ) else Set.Ioi (0 : ℝ)) := by
      intro k
      by_cases hkS : k ∈ S
      · simp [w, hkS]
      · by_cases hk : k = i
        · subst hk
          simp [w, hiS, htiPos]
        · simp [w, hkS, hk]
    have hDotEq : dotProduct y w = c + y i * t := by
      -- Split off the distinguished `i`-coordinate and rewrite the remaining coordinates using
      -- that `w` matches the simple off-support `0/1` pattern there.
      calc
        dotProduct y w = Finset.sum Finset.univ (fun k : Fin N => y k * w k) := by rfl
        _ = Finset.sum (Finset.univ.erase i) (fun k : Fin N => y k * w k) + y i * w i := by
              symm
              exact Finset.sum_erase_add (s := Finset.univ) (a := i)
                (f := fun k : Fin N => y k * w k) (by simp)
        _ = c + y i * t := by
              congr 1
              · unfold c
                refine Finset.sum_congr rfl ?_
                intro k hk
                have hki : k ≠ i := (Finset.mem_erase.mp hk).1
                by_cases hkS : k ∈ S
                · simp [w, hkS]
                · simp [w, hkS, hki]
              · simp [w, hiS, t]
    have hyiMul : y i * t = -(|c| + 1) := by
      have hyiNe : y i ≠ 0 := by linarith
      unfold t
      calc
        y i * ((|c| + 1) / (-y i))
            = y i * ((|c| + 1) * (-y i)⁻¹) := by rw [div_eq_mul_inv]
        _ = -((|c| + 1) * (y i * (y i)⁻¹)) := by ring
        _ = -((|c| + 1) * 1) := by rw [mul_inv_cancel₀ hyiNe]
        _ = -(|c| + 1) := by ring
    have hDotNeg : dotProduct y w < 0 := by
      rw [hDotEq, hyiMul]
      have hcle : c ≤ |c| := le_abs_self c
      linarith
    have hDotPos : 0 < dotProduct y w := hSep w hwMem
    linarith
  refine ⟨hOffNonneg, ?_⟩
  by_contra hNoPos
  push Not at hNoPos
  let w : Fin N → ℝ := fun k => if k ∈ S then 0 else 1
  have hwMem :
      ∀ k, w k ∈ (if k ∈ S then ({0} : Set ℝ) else Set.Ioi (0 : ℝ)) := by
    intro k
    by_cases hkS : k ∈ S
    · simp [w, hkS]
    · simp [w, hkS]
  have hyOffZero : ∀ k, k ∉ S → y k = 0 := by
    intro k hkS
    have hnonneg : 0 ≤ y k := hOffNonneg k hkS
    have hnonpos : y k ≤ 0 := hNoPos k hkS
    linarith
  have hDotZero : dotProduct y w = 0 := by
    rw [dotProduct]
    refine Finset.sum_eq_zero ?_
    intro k hk
    by_cases hkS : k ∈ S
    · simp [w, hkS]
    · have hyk : y k = 0 := hyOffZero k hkS
      simp [w, hkS, hyk]
  have hDotPos : 0 < dotProduct y w := hSep w hwMem
  exact (hDotPos.ne' hDotZero).elim

/-- One can choose a small positive perturbation size so that every old
support coordinate stays strictly positive after perturbing by `u`. -/
private lemma exists_pos_perturbation_pos_on_support
    {N : ℕ} {z u : Fin N → ℝ}
    (hzNonneg : 0 ≤ z) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, i ∈ Function.support z → 0 < z i + ε * u i := by
  classical
  let bad : Finset (Fin N) := Finset.univ.filter fun i => i ∈ Function.support z ∧ u i < 0
  by_cases hbad : bad.Nonempty
  · let ratio : Fin N → ℝ := fun i => z i / (-u i)
    let ratios : Finset ℝ := bad.image ratio
    have hRatiosNonempty : ratios.Nonempty := hbad.image ratio
    let ε : ℝ := ratios.min' hRatiosNonempty / 2
    have hεpos : 0 < ε := by
      -- The minimum ratio is positive because every bad support coordinate has `z i > 0` and
      -- `-u i > 0`.
      have hmem : ratios.min' hRatiosNonempty ∈ ratios := by
        simpa [ratios] using Finset.min'_mem ratios hRatiosNonempty
      rcases Finset.mem_image.1 hmem with ⟨i, hiBad, hiEq⟩
      have hiSupport : i ∈ Function.support z := (Finset.mem_filter.mp hiBad).2.1
      have huiNeg : u i < 0 := (Finset.mem_filter.mp hiBad).2.2
      have hziNe : z i ≠ 0 := by simpa [Function.support] using hiSupport
      have hziPos : 0 < z i := lt_of_le_of_ne (hzNonneg i) (Ne.symm hziNe)
      have hdenPos : 0 < -u i := by linarith
      have hratioPos : 0 < ratio i := by
        exact div_pos hziPos hdenPos
      simpa [ε, hiEq] using half_pos hratioPos
    refine ⟨ε, hεpos, ?_⟩
    intro i hiSupport
    have hziNe : z i ≠ 0 := by simpa [Function.support] using hiSupport
    have hziPos : 0 < z i := lt_of_le_of_ne (hzNonneg i) (Ne.symm hziNe)
    by_cases huiNeg : u i < 0
    · have hiBad : i ∈ bad := by
        exact Finset.mem_filter.mpr ⟨by simp, hiSupport, huiNeg⟩
      have hiMem : ratio i ∈ ratios := Finset.mem_image.mpr ⟨i, hiBad, rfl⟩
      have hminLe : ratios.min' hRatiosNonempty ≤ ratio i := by
        have h :=
          Finset.min'_le (s := ratios) (x := ratio i) hiMem
        have hproof :
            (⟨ratio i, hiMem⟩ : ratios.Nonempty) = hRatiosNonempty :=
          Subsingleton.elim _ _
        simpa [hproof] using h
      have hminPos : 0 < ratios.min' hRatiosNonempty := by
        have hmemMin : ratios.min' hRatiosNonempty ∈ ratios := by
          simpa [ratios] using Finset.min'_mem ratios hRatiosNonempty
        rcases Finset.mem_image.1 hmemMin with ⟨k, hkBad, hkEq⟩
        have hkSupport : k ∈ Function.support z := (Finset.mem_filter.mp hkBad).2.1
        have hukNeg : u k < 0 := (Finset.mem_filter.mp hkBad).2.2
        have hzkNe : z k ≠ 0 := by simpa [Function.support] using hkSupport
        have hzkPos : 0 < z k := lt_of_le_of_ne (hzNonneg k) (Ne.symm hzkNe)
        have hkDenPos : 0 < -u k := by linarith
        have hkRatioPos : 0 < ratio k := by
          exact div_pos hzkPos hkDenPos
        simpa [hkEq] using hkRatioPos
      have hεlt : ε < ratio i := by
        have hhalfLt : ratios.min' hRatiosNonempty / 2 < ratios.min' hRatiosNonempty := by
          nlinarith
        exact lt_of_lt_of_le (by simpa [ε] using hhalfLt) hminLe
      have hdenPos : 0 < -u i := by linarith
      have hbound : ε * (-u i) < z i := by
        exact (lt_div_iff₀ hdenPos).mp hεlt
      have hRewrite : z i + ε * u i = z i - ε * (-u i) := by ring
      rw [hRewrite]
      linarith
    · have huiNonneg : 0 ≤ u i := le_of_not_gt huiNeg
      nlinarith
  · refine ⟨1, zero_lt_one, ?_⟩
    intro i hiSupport
    have hziNe : z i ≠ 0 := by simpa [Function.support] using hiSupport
    have hziPos : 0 < z i := lt_of_le_of_ne (hzNonneg i) (Ne.symm hziNe)
    have huiNonneg : 0 ≤ u i := by
      by_contra huiNeg
      have hiBad : i ∈ bad := by
        exact Finset.mem_filter.mpr ⟨by simp, hiSupport, lt_of_not_ge huiNeg⟩
      exact hbad ⟨i, hiBad⟩
    nlinarith

/-- A sufficiently small positive perturbation preserves nonnegativity on
the old support and turns one new off-support positive coordinate on. -/
private lemma exists_nonneg_perturbation_support_card_lt
    {N : ℕ} {z u : Fin N → ℝ}
    (hzNonneg : 0 ≤ z)
    (huOffNonneg : ∀ i, i ∉ Function.support z → 0 ≤ u i)
    (huOffPos : ∃ j, j ∉ Function.support z ∧ 0 < u j) :
    ∃ ε : ℝ, 0 < ε ∧ 0 ≤ z + ε • u ∧
      (Function.support z).ncard < (Function.support (z + ε • u)).ncard := by
  rcases huOffPos with ⟨j, hjOff, hujPos⟩
  rcases exists_pos_perturbation_pos_on_support
      (z := z) (u := u) hzNonneg with
    ⟨ε, hεpos, hOldPos⟩
  have hNewNonneg : 0 ≤ z + ε • u := by
    intro i
    by_cases hiSupport : i ∈ Function.support z
    · exact le_of_lt (hOldPos i hiSupport)
    · have hziZero : z i = 0 := by simpa [Function.support] using hiSupport
      have huiNonneg : 0 ≤ u i := huOffNonneg i hiSupport
      simpa [Pi.smul_apply, hziZero] using mul_nonneg (le_of_lt hεpos) huiNonneg
  refine ⟨ε, hεpos, hNewNonneg, ?_⟩
  have hSupportSubset : Function.support z ⊆ Function.support (z + ε • u) := by
    intro i hiSupport
    have hpos : 0 < (z + ε • u) i := by
      simpa [Pi.smul_apply] using hOldPos i hiSupport
    simpa [Function.support] using (ne_of_gt hpos)
  have hjNew : j ∈ Function.support (z + ε • u) := by
    have hzjZero : z j = 0 := by simpa [Function.support] using hjOff
    have hpos : 0 < (z + ε • u) j := by
      simpa [Pi.smul_apply, hzjZero, smul_eq_mul] using mul_pos hεpos hujPos
    simpa [Function.support] using (ne_of_gt hpos)
  have hStrictSubset : Function.support z ⊂ Function.support (z + ε • u) := by
    refine ⟨hSupportSubset, ?_⟩
    intro hReverse
    exact hjOff (hReverse hjNew)
  exact Set.ncard_lt_ncard hStrictSubset

/-- A nonnegative vector of maximum support cardinality in `L` admits a
Tucker complementarity partner in `Lᗮ`. -/
lemma Submodule.exists_tuckerPartner_of_support_card_maximal
    {N : ℕ} (L : Submodule ℝ (Fin N → ℝ)) {z : Fin N → ℝ}
    (hzL : z ∈ L) (hzNonneg : 0 ≤ z)
    (hzMax :
      ∀ w : Fin N → ℝ, w ∈ L → 0 ≤ w →
        (Function.support w).ncard ≤ (Function.support z).ncard) :
    ∃ zStar : Fin N → ℝ,
      zStar ∈ orthogonalComplement N L ∧
        IsTuckerComplementarityPair z zStar := by
  classical
  -- Pin the support of `z` to zero and require strict positivity off it.
  let S : Set (Fin N) := Function.support z
  let U : Submodule ℝ (Fin N → ℝ) :=
    { carrier := {u : Fin N → ℝ | ∀ i, i ∉ S → u i = 0}
      zero_mem' := by
        intro i hiS
        simp
      add_mem' := by
        intro u v hu hv i hiS
        simp [hu i hiS, hv i hiS]
      smul_mem' := by
        intro c u hu i hiS
        simp [hu i hiS] }
  let M : Submodule ℝ (Fin N → ℝ) := orthogonalComplement N (L ⊔ U)
  let I : Fin N → Set ℝ := fun i => if i ∈ S then ({0} : Set ℝ) else Set.Ioi (0 : ℝ)
  have hI_interval : ∀ i, Set.OrdConnected (I i) := by
    intro i
    by_cases hiS : i ∈ S
    · simpa [I, hiS] using (Set.ordConnected_singleton : Set.OrdConnected ({0} : Set ℝ))
    · simpa [I, hiS] using (Set.ordConnected_Ioi (a := (0 : ℝ)))
  have hI_nonempty : ∀ i, (I i).Nonempty := by
    intro i
    by_cases hiS : i ∈ S
    · exact ⟨0, by simp [I, hiS]⟩
    · exact ⟨1, by simp [I, hiS]⟩
  by_cases hPrimal : ∃ zStar : Fin N → ℝ, zStar ∈ M ∧ ∀ i, zStar i ∈ I i
  · rcases hPrimal with ⟨zStar, hzStarM, hzStarI⟩
    have hzStarOrth : zStar ∈ orthogonalComplement N L := by
      -- Membership in `(L ⊔ U)ᗮ` implies orthogonality to `L` by restricting the test vectors.
      change zStar ∈ orthogonalComplement N (L ⊔ U) at hzStarM
      exact fun x hx ↦ hzStarM x (Submodule.mem_sup.mpr ⟨x, hx, 0, U.zero_mem, by simp⟩)
    have hzStarNonneg : 0 ≤ zStar := by
      intro i
      by_cases hiS : i ∈ S
      · have hzStarZero : zStar i = 0 := by
          simpa [I, hiS] using hzStarI i
        simp [hzStarZero]
      · have hzStarPos : 0 < zStar i := by
          simpa [I, hiS] using hzStarI i
        exact le_of_lt hzStarPos
    refine ⟨zStar, hzStarOrth, hzNonneg, hzStarNonneg, ?_⟩
    intro i
    by_cases hiS : i ∈ S
    · have hziNe : z i ≠ 0 := by simpa [S, Function.support] using hiS
      have hziPos : 0 < z i := lt_of_le_of_ne (hzNonneg i) (Ne.symm hziNe)
      have hzStarZero : zStar i = 0 := by simpa [I, hiS] using hzStarI i
      exact Or.inl ⟨hziPos, hzStarZero⟩
    · have hziZero : z i = 0 := by simpa [S, Function.support] using hiS
      have hzStarPos : 0 < zStar i := by simpa [I, hiS] using hzStarI i
      exact Or.inr ⟨hziZero, hzStarPos⟩
  · have hdisjoint : Disjoint (M : Set (Fin N → ℝ)) (Set.univ.pi I) :=
      Set.disjoint_left.mpr fun w hwM hwI ↦ hPrimal ⟨w, hwM, Set.mem_univ_pi.mp hwI⟩
    obtain ⟨y, hyOrthM, hSep⟩ :=
      M.exists_pos_dotProduct_of_disjoint_pi I hI_interval hI_nonempty hdisjoint
    have hSepPinned :
        ∀ w : Fin N → ℝ,
          (∀ i, w i ∈ (if i ∈ S then ({0} : Set ℝ) else Set.Ioi (0 : ℝ))) →
            0 < dotProduct y w :=
      fun w hw ↦ hSep w (Set.mem_univ_pi.mpr hw)
    have hySup : y ∈ L ⊔ U := by
      change y ∈ orthogonalComplement N (orthogonalComplement N (L ⊔ U)) at hyOrthM
      rwa [orthogonalComplement_orthogonalComplement] at hyOrthM
    rcases Submodule.mem_sup.mp hySup with ⟨uL, huLL, uU, huUU, hyEq⟩
    rcases offSupport_sign_of_pinned_box_separator hSepPinned with
      ⟨hyOffNonneg, ⟨j, hjOff, hyjPos⟩⟩
    have huLOffNonneg : ∀ i, i ∉ Function.support z → 0 ≤ uL i := by
      intro i hiOff
      have huUiZero : uU i = 0 := huUU i (by simpa [S] using hiOff)
      have hyiEq : y i = uL i := by
        have hCoord : y i = uL i + uU i := by
          simpa using (congrArg (fun w => w i) hyEq).symm
        simpa [huUiZero] using hCoord
      have hyiNonneg : 0 ≤ y i := hyOffNonneg i (by simpa [S] using hiOff)
      simpa [hyiEq] using hyiNonneg
    have huLOffPos : ∃ j, j ∉ Function.support z ∧ 0 < uL j := by
      refine ⟨j, by simpa [S] using hjOff, ?_⟩
      have huUjZero : uU j = 0 := huUU j hjOff
      have hyjEq : y j = uL j := by
        have hCoord : y j = uL j + uU j := by
          simpa using (congrArg (fun w => w j) hyEq).symm
        simpa [huUjZero] using hCoord
      simpa [hyjEq] using hyjPos
    rcases exists_nonneg_perturbation_support_card_lt
        (z := z) (u := uL) hzNonneg huLOffNonneg huLOffPos with
      ⟨ε, hεpos, hPertNonneg, hCardLt⟩
    have hPertMem : z + ε • uL ∈ L := by
      exact L.add_mem hzL (L.smul_mem ε huLL)
    have hCardLe :
        (Function.support (z + ε • uL)).ncard ≤ (Function.support z).ncard :=
      hzMax (z + ε • uL) hPertMem hPertNonneg
    exfalso
    exact (lt_irrefl (Function.support z).ncard) (lt_of_lt_of_le hCardLt hCardLe)

/-- In a zero dot product of coordinatewise nonnegative vectors, any
strictly positive coordinate on one side forces the corresponding coordinate on the other side
to vanish. -/
private lemma coord_eq_zero_of_dotProduct_eq_zero_of_pos
    {N : ℕ} {x y : Fin N → ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hdot : dotProduct y x = 0)
    {i : Fin N} (hyi : 0 < y i) :
    x i = 0 := by
  have hTermsNonneg : ∀ j ∈ Finset.univ, 0 ≤ y j * x j := by
    intro j hj
    exact mul_nonneg (hy j) (hx j)
  have hZeroSum : ∑ j, y j * x j = 0 := by
    simpa [dotProduct] using hdot
  have hTermZero :
      y i * x i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hTermsNonneg).1 hZeroSum i (by simp)
  exact (mul_eq_zero.mp hTermZero).resolve_left hyi.ne'

/-- In a Tucker pair, the support of the dual vector is exactly the
complement of the primal support. -/
lemma IsTuckerComplementarityPair.support_right_eq_compl
    {N : ℕ} {z zStar : Fin N → ℝ}
    (hPair : IsTuckerComplementarityPair z zStar) :
    Function.support zStar = (Function.support z)ᶜ := by
  ext i
  constructor
  · intro hi
    have hzStarNe : zStar i ≠ 0 := by
      simpa [Function.support] using hi
    rcases hPair.2.2 i with h | h
    · exact False.elim (hzStarNe h.2)
    · simp [Function.support, h.1]
  · intro hi
    have hzi0 : z i = 0 := by
      simpa [Function.support] using hi
    rcases hPair.2.2 i with h | h
    · exact False.elim (h.1.ne' hzi0)
    · simpa [Function.support] using h.2.ne'

/-- Any two Tucker pairs for the same subspace have the same primal and
dual supports. -/
lemma Submodule.tuckerPair_supports_eq
    {N : ℕ} {L : Submodule ℝ (Fin N → ℝ)}
    {z zStar z' zStar' : Fin N → ℝ}
    (hzL : z ∈ L) (hzStarOrth : zStar ∈ orthogonalComplement N L)
    (hPair : IsTuckerComplementarityPair z zStar)
    (hzL' : z' ∈ L) (hzStarOrth' : zStar' ∈ orthogonalComplement N L)
    (hPair' : IsTuckerComplementarityPair z' zStar') :
    Function.support z' = Function.support z ∧
      Function.support zStar' = Function.support zStar := by
  have hzNonneg : 0 ≤ z := hPair.1
  have hzStarNonneg : 0 ≤ zStar := hPair.2.1
  have hzNonneg' : 0 ≤ z' := hPair'.1
  have hzStarNonneg' : 0 ≤ zStar' := hPair'.2.1
  have hdotLeft : dotProduct zStar' z = 0 := hzStarOrth' z hzL
  have hdotRight : dotProduct zStar z' = 0 := hzStarOrth z' hzL'
  have hSubset : Function.support z ⊆ Function.support z' := by
    intro i hi
    have hziNe : z i ≠ 0 := by
      simpa [Function.support] using hi
    by_contra hi'
    have hz'i0 : z' i = 0 := by
      simpa [Function.support] using hi'
    have hzStar'iPos : 0 < zStar' i := by
      rcases hPair'.2.2 i with h | h
      · exact False.elim (h.1.ne' hz'i0)
      · exact h.2
    have hzi0 :
        z i = 0 :=
      coord_eq_zero_of_dotProduct_eq_zero_of_pos
        hzNonneg hzStarNonneg' hdotLeft hzStar'iPos
    exact hziNe hzi0
  have hSubset' : Function.support z' ⊆ Function.support z := by
    intro i hi
    have hz'iNe : z' i ≠ 0 := by
      simpa [Function.support] using hi
    by_contra hi'
    have hzi0 : z i = 0 := by
      simpa [Function.support] using hi'
    have hzStariPos : 0 < zStar i := by
      rcases hPair.2.2 i with h | h
      · exact False.elim (h.1.ne' hzi0)
      · exact h.2
    have hz'i0 :
        z' i = 0 :=
      coord_eq_zero_of_dotProduct_eq_zero_of_pos
        hzNonneg' hzStarNonneg hdotRight hzStariPos
    exact hz'iNe hz'i0
  have hSupportEq : Function.support z' = Function.support z :=
    Set.Subset.antisymm hSubset' hSubset
  refine ⟨hSupportEq, ?_⟩
  calc
    Function.support zStar' = (Function.support z')ᶜ := hPair'.support_right_eq_compl
    _ = (Function.support z)ᶜ := by rw [hSupportEq]
    _ = Function.support zStar := hPair.support_right_eq_compl.symm

/-- Tucker complementarity gives, for any subspace `L ⊆ ℝ^N`,
nonnegative vectors `z ∈ L` and `z⋆ ∈ Lᗮ` such that for each index `i`, either `z i > 0` and
`z⋆ i = 0`, or `z i = 0` and `z⋆ i > 0`. Moreover, the supports of `z` and `z⋆` are uniquely
determined by `L`, even though the vectors themselves need not be unique. -/
theorem Submodule.exists_tuckerPair_with_unique_supports
    {N : ℕ} (L : Submodule ℝ (Fin N → ℝ)) :
    ∃ z zStar : Fin N → ℝ,
      z ∈ L ∧
      zStar ∈ orthogonalComplement N L ∧
      IsTuckerComplementarityPair z zStar ∧
      ∀ z' zStar' : Fin N → ℝ,
        z' ∈ L →
        zStar' ∈ orthogonalComplement N L →
        IsTuckerComplementarityPair z' zStar' →
        Function.support z' = Function.support z ∧
          Function.support zStar' = Function.support zStar := by
  classical
  -- Choose a nonnegative vector of maximal support and obtain its dual partner
  -- by testing feasibility in the box pinned to zero on that support.
  rcases exists_nonnegative_support_card_maximal L with
    ⟨z, hzL, hzNonneg, hzMax⟩
  rcases Submodule.exists_tuckerPartner_of_support_card_maximal
      (L := L) hzL hzNonneg hzMax with
    ⟨zStar, hzStarOrth, hPair⟩
  refine ⟨z, zStar, hzL, hzStarOrth, hPair, ?_⟩
  intro z' zStar' hzL' hzStarOrth' hPair'
  exact Submodule.tuckerPair_supports_eq
    hzL hzStarOrth hPair hzL' hzStarOrth' hPair'

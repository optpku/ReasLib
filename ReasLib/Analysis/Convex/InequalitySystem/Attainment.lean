/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.InequalitySystem
public import ReasLib.Analysis.Convex.Polyhedral.Epigraph
public import ReasLib.Analysis.Convex.RecessionFunction.Sublevel
import ReasLib.Analysis.Convex.Helly.Recession
import ReasLib.Data.EReal.Infimum.Attainment
import Mathlib.Tactic

/-!
# Attainment for convex inequality systems

A closed proper convex objective attains its infimum on a nonempty
feasible set of closed proper convex inequalities when the objective and
constraints have only the zero recession direction in common. Attainment
also holds if a finite polyhedral block makes every common recession
direction a direction of constancy for the objective and all constraints
outside the block. The argument applies a recession form of Helly's
theorem to a family of objective sublevels and constraint zero sublevels.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 27.
-/

@[expose] public section

open scoped Pointwise
open ReasLib.Analysis.Convex

namespace ERealFunction

/-- The objective and all constraints have only the zero vector as a common recession direction. -/
def HasNoCommonRecessionDirections {n : ℕ} {ι : Type*}
    (f₀ : (Fin n → ℝ) → EReal) (fi : ι → (Fin n → ℝ) → EReal) : Prop :=
  ∀ y, y ∈ recessionConeEReal f₀ → (∀ i, y ∈ recessionConeEReal (fi i)) → y = 0

/-- A finite block of constraints is polyhedral, and each direction common to the objective
and all constraints has recession value zero in both signs for the objective and every
constraint outside that block. -/
def FinitePolyhedralRecessionControl {n : ℕ} {ι : Type*}
    (f₀ : (Fin n → ℝ) → EReal) (fi : ι → (Fin n → ℝ) → EReal) : Prop :=
  ∃ I₀ : Set ι, I₀.Finite ∧ (∀ i ∈ I₀, IsPolyhedralConvexFunction n (fi i)) ∧
    ∀ y, y ∈ recessionConeEReal f₀ → (∀ i, y ∈ recessionConeEReal (fi i)) →
      (recessionFunctionEReal f₀ y = 0 ∧ recessionFunctionEReal f₀ (-y) = 0) ∧
      ∀ i ∉ I₀, recessionFunctionEReal (fi i) y = 0 ∧ recessionFunctionEReal (fi i) (-y) = 0

/-- A recession direction of a nonempty zero sublevel is a recession direction of the function. -/
private theorem recession_of_mem_zeroSublevelCone {n : ℕ} (g : (Fin n → ℝ) → EReal)
    (hg_closed : ClosedConvexFunction g) (hg_proper : ProperConvexFunctionOn Set.univ g)
    (hzero_nonempty : (realSublevelSet g 0).Nonempty) {y : Fin n → ℝ}
    (hy : y ∈ Set.rayRecessionCone ℝ (realSublevelSet g 0)) : y ∈ recessionConeEReal g :=
  (mem_rayRecessionCone_realSublevelSet_iff g hg_closed hg_proper hzero_nonempty).mp hy

/-- A direction of constancy lies in the lineality space of every nonempty real sublevel. -/
private theorem mem_sublevelLineality_of_constancy {n : ℕ} (g : (Fin n → ℝ) → EReal)
    (hg_closed : ClosedConvexFunction g) (hg_proper : ProperConvexFunctionOn Set.univ g)
    {α : ℝ} (hα_nonempty : (realSublevelSet g α).Nonempty) {y : Fin n → ℝ}
    (hy : recessionFunctionEReal g y = 0 ∧ recessionFunctionEReal g (-y) = 0) :
    y ∈ (-Set.rayRecessionCone ℝ (realSublevelSet g α)) ∩
      Set.rayRecessionCone ℝ (realSublevelSet g α) := by
  refine ⟨Set.mem_neg.mpr ?_, ?_⟩
  · exact (mem_rayRecessionCone_realSublevelSet_iff g hg_closed hg_proper hα_nonempty).mpr hy.2.le
  · exact (mem_rayRecessionCone_realSublevelSet_iff g hg_closed hg_proper hα_nonempty).mpr hy.1.le

/-- The family consists of the zero sublevels of the constraints and the selected real sublevels
of the objective. -/
private def mixedLevelFamily
    {n : ℕ} {ι : Type*}
    (f₀ : (Fin n → ℝ) → EReal)
    (fi : ι → (Fin n → ℝ) → EReal)
    (β : ℕ → ℝ) :
    Sum ι ℕ → Set (Fin n → ℝ)
  | Sum.inl i => realSublevelSet (fi i) 0
  | Sum.inr k => realSublevelSet f₀ (β k)

/-- When the selected levels decrease and each admits a feasible point, the mixed family
consists of nonempty closed convex sets with the finite intersection property. -/
private theorem mixedLevelFamily_finiteIntersections
    {n : ℕ} {ι : Type*} (f₀ : (Fin n → ℝ) → EReal)
    (fi : ι → (Fin n → ℝ) → EReal)
    (hf₀_closed : ClosedConvexFunction f₀)
    (hfi_closed : ∀ i : ι, ClosedConvexFunction (fi i))
    (hconsistent : Set.Nonempty (inequalityFeasibleSet fi))
    (β : ℕ → ℝ)
    (hβmono : ∀ {k l : ℕ}, k ≤ l → (β l : EReal) ≤ (β k : EReal))
    (hβpts :
      ∀ k : ℕ,
        ∃ x : Fin n → ℝ, x ∈ inequalityFeasibleSet fi ∧ f₀ x ≤ (β k : EReal)) :
    let Aβ := mixedLevelFamily f₀ fi β
    (∀ j : Sum ι ℕ, (Aβ j).Nonempty) ∧
      (∀ j : Sum ι ℕ, IsClosed (Aβ j)) ∧
      (∀ j : Sum ι ℕ, Convex ℝ (Aβ j)) ∧
      (∀ s : Finset (Sum ι ℕ), s.card ≤ n + 1 →
        ∃ x : Fin n → ℝ, ∀ j ∈ s, x ∈ Aβ j) := by
  classical
  let Aβ := mixedLevelFamily f₀ fi β
  have hNonempty : ∀ j : Sum ι ℕ, (Aβ j).Nonempty := by
    intro j
    cases j with
    | inl i =>
        rcases hconsistent with ⟨x, hx⟩
        refine ⟨x, ?_⟩
        simpa [Aβ, mixedLevelFamily, realSublevelSet,
          inequalityFeasibleSet] using hx i
    | inr k =>
        rcases hβpts k with ⟨x, _hxC, hxLe⟩
        exact ⟨x, by
          simpa [Aβ, mixedLevelFamily, realSublevelSet] using hxLe⟩
  have hClosed : ∀ j : Sum ι ℕ, IsClosed (Aβ j) := by
    intro j
    cases j with
    | inl i =>
        exact (sublevel_closed_convex_of_closedConvex (hfi_closed i) 0).1
    | inr k =>
        exact (sublevel_closed_convex_of_closedConvex hf₀_closed (β k)).1
  have hConvex : ∀ j : Sum ι ℕ, Convex ℝ (Aβ j) := by
    intro j
    cases j with
    | inl i =>
        change Convex ℝ {x : Fin n → ℝ | fi i x ≤ ((0 : ℝ) : EReal)}
        exact (sublevel_closed_convex_of_closedConvex (hfi_closed i) 0).2
    | inr k =>
        change Convex ℝ {x : Fin n → ℝ | f₀ x ≤ (β k : EReal)}
        exact (sublevel_closed_convex_of_closedConvex hf₀_closed (β k)).2
  have hFiniteIntersection :
      ∀ s : Finset (Sum ι ℕ), s.card ≤ n + 1 →
        ∃ x : Fin n → ℝ, ∀ j ∈ s, x ∈ Aβ j := by
    intro s _hs
    let γ : Sum ι ℕ → ℕ := fun j =>
      match j with
      | Sum.inl _ => 0
      | Sum.inr k => k + 1
    let K : ℕ := s.sup γ
    by_cases hK : K = 0
    · rcases hconsistent with ⟨x, hxC⟩
      refine ⟨x, ?_⟩
      intro j hj
      cases j with
      | inl i =>
          simpa [Aβ, mixedLevelFamily, realSublevelSet,
            inequalityFeasibleSet] using hxC i
      | inr k =>
          have hkLe : k + 1 ≤ K := by
            simpa [γ, K] using (Finset.le_sup hj : γ (Sum.inr k) ≤ s.sup γ)
          exact False.elim (by omega)
    · have hKpos : 0 < K := Nat.pos_of_ne_zero hK
      let kMax : ℕ := K - 1
      rcases hβpts kMax with ⟨x, hxC, hxLeMax⟩
      refine ⟨x, ?_⟩
      intro j hj
      cases j with
      | inl i =>
          simpa [Aβ, mixedLevelFamily, realSublevelSet,
            inequalityFeasibleSet] using hxC i
      | inr k =>
          have hkSuccLe : k + 1 ≤ K := by
            simpa [γ, K] using (Finset.le_sup hj : γ (Sum.inr k) ≤ s.sup γ)
          have hkLeMax : k ≤ kMax := by
            dsimp [kMax]
            exact Nat.le_pred_of_lt (Nat.succ_le_iff.mp hkSuccLe)
          have hxLek : f₀ x ≤ (β k : EReal) := le_trans hxLeMax (hβmono hkLeMax)
          simpa [Aβ, mixedLevelFamily, realSublevelSet] using hxLek
  exact ⟨hNonempty, hClosed, hConvex, hFiniteIntersection⟩

/-- A finite polyhedral block controlling function recession also controls the recession
directions of the mixed sublevel family. -/
private theorem mixedLevelFamily_recessionControl
    {n : ℕ} {ι : Type*} (f₀ : (Fin n → ℝ) → EReal)
    (fi : ι → (Fin n → ℝ) → EReal)
    (hf₀_closed : ClosedConvexFunction f₀)
    (hf₀_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f₀)
    (hfi_closed : ∀ i : ι, ClosedConvexFunction (fi i))
    (hfi_proper : ∀ i : ι, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fi i))
    (hconsistent : Set.Nonempty (inequalityFeasibleSet fi))
    (β : ℕ → ℝ)
    (hβpts :
      ∀ k : ℕ,
        ∃ x : Fin n → ℝ, x ∈ inequalityFeasibleSet fi ∧ f₀ x ≤ (β k : EReal))
    (hcontrol : FinitePolyhedralRecessionControl f₀ fi) :
    HasFinitePolyhedralRecessionControl (n := n)
      (mixedLevelFamily f₀ fi β) := by
  classical
  rcases hcontrol with ⟨I₀, hI₀finite, hI₀poly, hConstCommon⟩
  let I₀fin : Finset ι := hI₀finite.toFinset
  have hzero_nonempty : ∀ i : ι, (realSublevelSet (fi i) 0).Nonempty := by
    rcases hconsistent with ⟨x, hx⟩
    intro i
    refine ⟨x, ?_⟩
    simpa [realSublevelSet, inequalityFeasibleSet] using hx i
  have hObjectiveRec :
      ∀ {d : Fin n → ℝ},
        d ∈ Set.rayRecessionCone ℝ
            (mixedLevelFamily f₀ fi β (Sum.inr 0)) →
          d ∈ recessionConeEReal f₀ := by
    intro d hd
    rcases hβpts 0 with ⟨x0, _hx0C, hx0Le⟩
    have hβ0nonempty : (realSublevelSet f₀ (β 0)).Nonempty := by
      exact ⟨x0, by simpa [realSublevelSet] using hx0Le⟩
    exact
      (mem_rayRecessionCone_realSublevelSet_iff
        (g := f₀) hf₀_closed hf₀_proper hβ0nonempty).1
        (by simpa [mixedLevelFamily] using hd)
  have hConstraintRec :
      ∀ {d : Fin n → ℝ}, (∀ i : ι,
        d ∈ Set.rayRecessionCone ℝ
          (mixedLevelFamily f₀ fi β (Sum.inl i))) →
          ∀ i : ι, d ∈ recessionConeEReal (fi i) := by
    intro d hdAll i
    exact
      recession_of_mem_zeroSublevelCone
        (g := fi i) (hg_closed := hfi_closed i) (hg_proper := hfi_proper i)
        (hzero_nonempty := hzero_nonempty i)
        (by simpa [mixedLevelFamily] using hdAll i)
  let J₀ : Finset (Sum ι ℕ) := I₀fin.image (fun x : ι => (Sum.inl x : Sum ι ℕ))
  refine ⟨J₀, ?_, ?_⟩
  · intro j hj
    have hj' : j ∈ I₀fin.image (fun x : ι => (Sum.inl x : Sum ι ℕ)) := by
      simpa [J₀] using hj
    rcases Finset.mem_image.mp hj' with
      ⟨i, hi, rfl⟩
    have hiI₀ : i ∈ I₀ := by
      simpa [I₀fin] using hi
    exact
      (hI₀poly i hiI₀).realSublevelSet 0
  · intro d hdAll j hj
    have hdRec₀ : d ∈ recessionConeEReal f₀ := hObjectiveRec (hdAll (Sum.inr 0))
    have hdRecFi : ∀ i : ι, d ∈ recessionConeEReal (fi i) := by
      intro i
      exact hConstraintRec (fun i' => hdAll (Sum.inl i')) i
    have hConst := hConstCommon d hdRec₀ hdRecFi
    cases j with
    | inl i =>
        have hiNotI₀ : i ∉ I₀ := by
          intro hiI₀
          have hiMem : i ∈ I₀fin := by
            simpa [I₀fin] using hiI₀
          have : Sum.inl i ∈ J₀ := by
            simpa [J₀] using (Finset.mem_image.mpr ⟨i, hiMem, rfl⟩ :
              Sum.inl i ∈ I₀fin.image (fun x : ι => (Sum.inl x : Sum ι ℕ)))
          exact hj this
        have hiConst := hConst.2 i hiNotI₀
        simpa [mixedLevelFamily] using
          mem_sublevelLineality_of_constancy
            (g := fi i) (hg_closed := hfi_closed i) (hg_proper := hfi_proper i)
            (hα_nonempty := hzero_nonempty i) hiConst
    | inr k =>
        rcases hβpts k with ⟨xk, _hxkC, hxkLe⟩
        have hβknonempty : (realSublevelSet f₀ (β k)).Nonempty := by
          exact ⟨xk, by simpa [realSublevelSet] using hxkLe⟩
        simpa [mixedLevelFamily] using
          mem_sublevelLineality_of_constancy
            (g := f₀) (hg_closed := hf₀_closed) (hg_proper := hf₀_proper)
            (hα_nonempty := hβknonempty) hConst.1

/-- Finite polyhedral recession control gives both a lower bound and a minimizer by applying
the intersection theorem to two decreasing sequences of objective sublevels. -/
private theorem exists_min_of_finitePolyhedralRecessionControl
    {n : ℕ} {ι : Type*} (f₀ : (Fin n → ℝ) → EReal)
    (fi : ι → (Fin n → ℝ) → EReal)
    (hf₀_closed : ClosedConvexFunction f₀)
    (hf₀_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f₀)
    (hfi_closed : ∀ i : ι, ClosedConvexFunction (fi i))
    (hfi_proper : ∀ i : ι, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fi i))
    (hconsistent : Set.Nonempty (inequalityFeasibleSet fi))
    (hcontrol : FinitePolyhedralRecessionControl f₀ fi) :
    (∃ x : inequalityFeasibleSet fi, f₀ x = ⨅ y : inequalityFeasibleSet fi, f₀ y) := by
  classical
  let C : Set (Fin n → ℝ) := inequalityFeasibleSet fi
  by_cases hallTop : ∀ x : Fin n → ℝ, x ∈ C → f₀ x = (⊤ : EReal)
  · -- If every feasible objective value is `⊤`, the constrained infimum is attained trivially.
    obtain ⟨x, hx⟩ := hconsistent
    refine ⟨⟨x, hx⟩, ?_⟩
    change f₀ x = ⨅ y : C, f₀ y
    rw [hallTop x hx]
    exact le_antisymm (le_iInf fun y => (hallTop y y.property).ge) le_top
  · have hnotbot : ∀ x : Fin n → ℝ, f₀ x ≠ (⊥ : EReal) := by
      intro x
      exact hf₀_proper.2.2 x (by simp)
    have hfinitePoint : ∃ x0 : Fin n → ℝ, x0 ∈ C ∧ f₀ x0 < (⊤ : EReal) := by
      by_contra hNoFinite
      push Not at hNoFinite
      apply hallTop
      intro x hxC
      by_contra hxneTop
      exact
        (not_le_of_gt (lt_top_iff_ne_top.mpr hxneTop))
          (hNoFinite x hxC)
    rcases hfinitePoint with ⟨x0, hx0C, hx0Top⟩
    have hBelowEveryLevel_of_not_lower :
        (¬ ∃ m : ℝ, ∀ x : Fin n → ℝ, x ∈ C → (m : EReal) ≤ f₀ x) →
          ∀ m : ℝ, ∃ x : Fin n → ℝ, x ∈ C ∧ f₀ x < (m : EReal) := by
      intro hNoLower m
      by_contra hNoPoint
      push Not at hNoPoint
      exact hNoLower ⟨m, by
        intro x hxC
        exact hNoPoint x hxC⟩
    have hLowerBound : ∃ m : ℝ, ∀ x : Fin n → ℝ, x ∈ C → (m : EReal) ≤ f₀ x := by
      by_contra hNoLower
      have hBelowEveryLevel := hBelowEveryLevel_of_not_lower hNoLower
      let βLower : ℕ → ℝ := fun k => -(k : ℝ)
      have hβLowerMono :
          ∀ {k l : ℕ}, k ≤ l → (βLower l : EReal) ≤ (βLower k : EReal) := by
        intro k l hkl
        simpa [βLower] using
          (show ((-(l : ℝ)) : EReal) ≤ ((-(k : ℝ)) : EReal) by
            exact_mod_cast
              (neg_le_neg (show (k : ℝ) ≤ l by exact_mod_cast hkl)))
      have hβLowerPts :
          ∀ k : ℕ, ∃ x : Fin n → ℝ, x ∈ C ∧ f₀ x ≤ (βLower k : EReal) := by
        intro k
        rcases hBelowEveryLevel (βLower k) with ⟨x, hxC, hxLt⟩
        exact ⟨x, hxC, le_of_lt hxLt⟩
      rcases
          mixedLevelFamily_finiteIntersections
            (f₀ := f₀) (fi := fi) hf₀_closed hfi_closed hconsistent βLower
            hβLowerMono hβLowerPts with
        ⟨hNonempty, hClosed, hConvex, hFiniteIntersection⟩
      obtain ⟨xBad, hxBadAll⟩ :=
        helly_of_finitePolyhedralRecessionControl
          (C := mixedLevelFamily f₀ fi βLower)
          (_hCnonempty := hNonempty)
          (hCclosed := hClosed)
          (hCconvex := hConvex)
          (hWeakerRecession :=
            mixedLevelFamily_recessionControl
              (f₀ := f₀) (fi := fi) hf₀_closed hf₀_proper hfi_closed hfi_proper
              hconsistent βLower hβLowerPts hcontrol)
          (hFiniteIntersectionNonempty := hFiniteIntersection)
      have hxBadAtZero : f₀ xBad ≤ (0 : EReal) := by
        simpa [mixedLevelFamily, realSublevelSet, βLower] using
          hxBadAll (Sum.inr 0)
      have hxBadTop : f₀ xBad ≠ (⊤ : EReal) := by
        intro hxTop
        have : (⊤ : EReal) ≤ (0 : EReal) := by
          simpa [hxTop] using hxBadAtZero
        exact (not_top_le_coe 0) this
      let a : ℝ := (f₀ xBad).toReal
      let k : ℕ := Nat.ceil (-a) + 1
      have hkNot : ¬ f₀ xBad ≤ ((-(k : ℝ)) : EReal) := by
        have hacoe : (((a : ℝ) : EReal)) = f₀ xBad := by
          simpa [a] using EReal.coe_toReal (x := f₀ xBad) hxBadTop (hnotbot xBad)
        have hkReal : -a < (k : ℝ) := by
          have : -a < ((Nat.ceil (-a) : ℕ) + 1 : ℕ) := by
            have hceil : -a ≤ Nat.ceil (-a) := Nat.le_ceil (-a)
            have : -a < (Nat.ceil (-a) : ℝ) + 1 := by
              linarith
            exact_mod_cast this
          simpa [k] using this
        have hkReal' : (-(k : ℝ)) < a := by
          linarith
        have hkLt : ((-(k : ℝ)) : EReal) < f₀ xBad := by
          rw [← hacoe]
          exact_mod_cast hkReal'
        exact not_le_of_gt hkLt
      have hxBadAtK : f₀ xBad ≤ (βLower k : EReal) := by
        simpa [mixedLevelFamily, realSublevelSet] using
          hxBadAll (Sum.inr k)
      exact hkNot (by simpa [βLower] using hxBadAtK)
    let infC : EReal := ⨅ y : C, f₀ y
    have hInfFinite : infC ≠ ⊤ ∧ infC ≠ ⊥ := by
      constructor
      · have hUpper : infC ≤ f₀ x0 := by
          simpa [infC] using (iInf_le (fun y : C => f₀ y) ⟨x0, hx0C⟩)
        exact lt_top_iff_ne_top.mp (lt_of_le_of_lt hUpper hx0Top)
      · rcases hLowerBound with ⟨m, hm⟩
        have hLower : (m : EReal) ≤ infC := by
          refine le_iInf ?_
          intro y
          exact hm y y.property
        exact ne_of_gt (lt_of_lt_of_le (by simp) hLower)
    let βApprox : ℕ → ℝ := fun k => infC.toReal + 1 / (k + 1 : ℝ)
    have hβApproxMono :
        ∀ {k l : ℕ}, k ≤ l → (βApprox l : EReal) ≤ (βApprox k : EReal) := by
      intro k l hkl
      have hkpos : (0 : ℝ) < k + 1 := by positivity
      have hkle : (k + 1 : ℝ) ≤ l + 1 := by
        exact_mod_cast Nat.succ_le_succ hkl
      have hdiv : 1 / (l + 1 : ℝ) ≤ 1 / (k + 1 : ℝ) := by
        exact one_div_le_one_div_of_le hkpos hkle
      exact_mod_cast (show βApprox l ≤ βApprox k by
        dsimp [βApprox]
        linarith)
    have hβApproxPts :
        ∀ k : ℕ, ∃ x : Fin n → ℝ, x ∈ C ∧ f₀ x ≤ (βApprox k : EReal) := by
      intro k
      suffices hlt : infC < (βApprox k : EReal) by
        obtain ⟨x, hx⟩ := iInf_lt_iff.mp hlt
        exact ⟨x, x.property, hx.le⟩
      have hInfCoe : (((infC.toReal : ℝ)) : EReal) = infC := by
        simpa [infC] using EReal.coe_toReal (x := infC) hInfFinite.1 hInfFinite.2
      have hRealLt : infC.toReal < βApprox k := by
        dsimp [βApprox]
        have hpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
        linarith
      have hERealLt : (((infC.toReal : ℝ)) : EReal) < (βApprox k : EReal) := by
        exact_mod_cast hRealLt
      calc
        infC = (((infC.toReal : ℝ)) : EReal) := hInfCoe.symm
        _ < (βApprox k : EReal) := hERealLt
    rcases
        mixedLevelFamily_finiteIntersections
          (f₀ := f₀) (fi := fi) hf₀_closed hfi_closed hconsistent βApprox
          hβApproxMono hβApproxPts with
      ⟨hNonempty, hClosed, hConvex, hFiniteIntersection⟩
    obtain ⟨xBar, hxBarAll⟩ :=
      helly_of_finitePolyhedralRecessionControl
        (C := mixedLevelFamily f₀ fi βApprox)
        (_hCnonempty := hNonempty)
        (hCclosed := hClosed)
        (hCconvex := hConvex)
        (hWeakerRecession :=
          mixedLevelFamily_recessionControl
            (f₀ := f₀) (fi := fi) hf₀_closed hf₀_proper hfi_closed hfi_proper
            hconsistent βApprox hβApproxPts hcontrol)
        (hFiniteIntersectionNonempty := hFiniteIntersection)
    have hxBarC : xBar ∈ C := by
      intro i
      simpa [C, inequalityFeasibleSet, mixedLevelFamily,
        realSublevelSet] using hxBarAll (Sum.inl i)
    have hxBarApprox :
        ∀ k : ℕ, f₀ xBar ≤ (βApprox k : EReal) := by
      intro k
      simpa [mixedLevelFamily, realSublevelSet] using
        hxBarAll (Sum.inr k)
    have hxBarEq :
        f₀ xBar = infC :=
      EReal.eq_iInf_of_le_approx (f := fun y : C => f₀ y) ⟨xBar, hxBarC⟩
        hInfFinite.1 hInfFinite.2 hxBarApprox
    exact ⟨⟨xBar, hxBarC⟩, by simpa [C, infC] using hxBarEq⟩


/-- A closed proper convex objective attains its infimum over a nonempty system of closed
proper convex inequalities if zero is their only common recession direction, or if a finite
polyhedral block makes every common recession direction a direction of constancy of the
objective and every remaining constraint. -/
theorem exists_min_on_inequalityFeasibleSet_of_recession {n : ℕ} {ι : Type*}
    (f₀ : (Fin n → ℝ) → EReal) (fi : ι → (Fin n → ℝ) → EReal)
    (hf₀_closed : ClosedConvexFunction f₀)
    (hf₀_proper : ProperConvexFunctionOn Set.univ f₀)
    (hfi_closed : ∀ i, ClosedConvexFunction (fi i))
    (hfi_proper : ∀ i, ProperConvexFunctionOn Set.univ (fi i))
    (hconsistent : (inequalityFeasibleSet fi).Nonempty)
    (hcommon : HasNoCommonRecessionDirections f₀ fi ∨ FinitePolyhedralRecessionControl f₀ fi) :
    ∃ x : inequalityFeasibleSet fi, f₀ x = ⨅ y : inequalityFeasibleSet fi, f₀ y := by
  apply exists_min_of_finitePolyhedralRecessionControl f₀ fi
    hf₀_closed hf₀_proper hfi_closed hfi_proper hconsistent
  rcases hcommon with h | h
  · have hzero (g : (Fin n → ℝ) → EReal) (hp : ProperConvexFunctionOn Set.univ g) :
        recessionFunctionEReal g 0 = 0 := by
      have hdom : (effective_domain g).Nonempty := by
        rw [← effectiveDomain_univ_eq_effective_domain]
        exact properConvexFunctionOn_effectiveDomain_nonempty hp
      have hincr (x : Fin n → ℝ) (hx : x ∈ effective_domain g) : g (x + 0) - g x = 0 := by
        rw [add_zero]
        exact EReal.sub_self (ne_of_lt (mem_effective_domain.mp hx)) (hp.2.2 x (Set.mem_univ x))
      obtain ⟨x, hx⟩ := hdom
      apply le_antisymm
      · exact sSup_le fun r ⟨z, hz, hr⟩ => by rw [hr, hincr z hz]
      · exact le_sSup ⟨x, hx, (hincr x hx).symm⟩
    refine ⟨∅, Set.finite_empty, by simp, fun y hy hys => ?_⟩
    have hy0 := h y hy hys
    subst y
    simpa only [neg_zero] using
      And.intro (And.intro (hzero f₀ hf₀_proper) (hzero f₀ hf₀_proper))
        (fun i (_ : i ∉ (∅ : Set ι)) =>
          And.intro (hzero (fi i) (hfi_proper i)) (hzero (fi i) (hfi_proper i)))
  · exact h

end ERealFunction

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yunfei Zhang, Yunxi Duan, Zaiwen Wen
-/

public import ReasLib.Analysis.Convex.Cone.VerticalHull
public import ReasLib.Geometry.Convex.Conic
import ReasLib.Geometry.Convex.Cone.Caratheodory
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.Linarith

public import ReasLib.Analysis.Convex.HalfspaceSystem
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

open scoped BigOperators

/-- Conic combinations of the vertical vector and points of `Sstar` lie in `coneK`. -/
lemma conicCombination_mem_coneK {n m : Nat} (Sstar : Set ((Fin n → Real) × Real))
    (p : Fin m → (Fin n → Real) × Real) (lam0 : Real) (lam : Fin m → Real)
    (hp : ∀ i, p i ∈ Sstar) (hlam0 : 0 ≤ lam0) (hlam : ∀ i, 0 ≤ lam i) :
    lam0 • verticalVector n + ∑ i, lam i • p i ∈ coneK (n := n) Sstar := by
  rw [coneK_eq_pointedCone_hull]
  apply Submodule.add_mem
  · exact PointedCone.smul_mem _ hlam0 (PointedCone.subset_hull (by simp [adjoinVertical]))
  · apply Conic.PointedCone.conicCombination_mem (r := p)
    · exact fun i => PointedCone.subset_hull (Or.inl (hp i))
    · exact ⟨lam, hlam, rfl⟩

/-- Add two vertically split sums by adding their vertical coefficients and
concatenating their families of vectors and real coefficients. -/
lemma verticalCombination_add {n m1 m2 : Nat}
    (p1 : Fin m1 → (Fin n → Real) × Real) (p2 : Fin m2 → (Fin n → Real) × Real)
    (lam01 lam02 : Real) (lam1 : Fin m1 → Real) (lam2 : Fin m2 → Real) :
    (lam01 • verticalVector n + ∑ i, lam1 i • p1 i) +
        (lam02 • verticalVector n + ∑ i, lam2 i • p2 i) =
      (lam01 + lam02) • verticalVector n +
        ∑ i : Fin (m1 + m2), (Fin.append lam1 lam2 i) • (Fin.append p1 p2 i) := by
  classical
  have hsum :
      (∑ i : Fin (m1 + m2), (Fin.append lam1 lam2 i) • (Fin.append p1 p2 i)) =
        (∑ i : Fin m1, lam1 i • p1 i) + ∑ i : Fin m2, lam2 i • p2 i := by
    simpa [Fin.append_left, Fin.append_right] using
      (Fin.sum_univ_add (f := fun i : Fin (m1 + m2) =>
        (Fin.append lam1 lam2 i) • (Fin.append p1 p2 i)))
  have hsmul :
      lam01 • verticalVector n + lam02 • verticalVector n =
        (lam01 + lam02) • verticalVector n := by
    simp [add_smul]
  calc
    (lam01 • verticalVector n + ∑ i, lam1 i • p1 i) +
        (lam02 • verticalVector n + ∑ i, lam2 i • p2 i) =
        (lam01 • verticalVector n + lam02 • verticalVector n) +
          ((∑ i, lam1 i • p1 i) + ∑ i, lam2 i • p2 i) := by
            ac_rfl
    _ = (lam01 + lam02) • verticalVector n +
          ((∑ i, lam1 i • p1 i) + ∑ i, lam2 i • p2 i) := by
            simp [hsmul]
    _ = (lam01 + lam02) • verticalVector n +
          ∑ i : Fin (m1 + m2), (Fin.append lam1 lam2 i) • (Fin.append p1 p2 i) := by
            simp [hsum]

/-- Scaling a vertically split sum by any real scalar scales all its coefficients. -/
lemma verticalCombination_smul {n m : Nat} (t : Real)
    (p : Fin m → (Fin n → Real) × Real) (lam0 : Real) (lam : Fin m → Real) :
    t • (lam0 • verticalVector n + ∑ i, lam i • p i) =
      (t * lam0) • verticalVector n + ∑ i, (t * lam i) • p i := by
  classical
  have hsum :
      t • ∑ i, lam i • p i = ∑ i, t • (lam i • p i) := by
    simpa using
      (Finset.smul_sum (s := (Finset.univ : Finset (Fin m)))
        (f := fun i => lam i • p i) (r := t))
  calc
    t • (lam0 • verticalVector n + ∑ i, lam i • p i) =
        t • (lam0 • verticalVector n) + t • ∑ i, lam i • p i := by
          simp [smul_add]
    _ = (t * lam0) • verticalVector n + ∑ i, t • (lam i • p i) := by
          simp [hsum, smul_smul]
    _ = (t * lam0) • verticalVector n + ∑ i, (t * lam i) • p i := by
          simp [smul_smul]

/-- Elements of `adjoinVertical` admit a conic representation. -/
lemma exists_verticalCombination_of_mem_adjoinVertical {n : Nat} (Sstar : Set ((Fin n → Real) × Real))
    {q : (Fin n → Real) × Real} (hq : q ∈ adjoinVertical (n := n) Sstar) :
    ∃ (m : Nat) (p : Fin m → (Fin n → Real) × Real) (lam0 : Real) (lam : Fin m → Real),
      (∀ i, p i ∈ Sstar) ∧ 0 ≤ lam0 ∧ (∀ i, 0 ≤ lam i) ∧
        q = lam0 • verticalVector n + ∑ i, lam i • p i := by
  rcases hq with hq | hq
  ·
    refine ⟨1, (fun _ => q), 0, (fun _ => 1), ?_, ?_, ?_, ?_⟩
    · intro i
      simpa using hq
    · simp
    · intro i
      simp
    · simp
  ·
    have hq' : q = verticalVector n := by
      simpa using hq
    refine ⟨0, (fun i : Fin 0 => (0, 0)), 1, (fun i : Fin 0 => 0), ?_, ?_, ?_, ?_⟩
    · intro i
      exact (Fin.elim0 i)
    · simp
    · intro i
      exact (Fin.elim0 i)
    · simp [hq']

/-- Split a conic combination over `adjoinVertical` into vertical and `Sstar` parts. -/
lemma split_adjoinVertical_conicCombination {n k : Nat}
    (Sstar : Set ((Fin n → Real) × Real))
    (v : Fin k → (Fin n → Real) × Real) (c : Fin k → Real)
    (hv : ∀ i, v i ∈ adjoinVertical (n := n) Sstar) (hc : ∀ i, 0 ≤ c i) :
    ∃ m : Nat, m ≤ k ∧
      ∃ (p : Fin m → (Fin n → Real) × Real) (lam0 : Real) (lam : Fin m → Real),
        (∀ i, p i ∈ Sstar) ∧ 0 ≤ lam0 ∧ (∀ i, 0 ≤ lam i) ∧
          (∑ i, c i • v i) = lam0 • verticalVector n + ∑ i, lam i • p i := by
  classical
  by_cases hSstar : Sstar = ∅
  ·
    have hv' : ∀ i, v i = verticalVector n := by
      intro i
      have hmem := hv i
      simpa [adjoinVertical, hSstar] using hmem
    let lam0 : Real := ∑ i, c i
    have hlam0 : 0 ≤ lam0 := by
      refine Finset.sum_nonneg ?_
      intro i hi
      exact hc i
    have hEq :
        ∑ i, c i • v i = lam0 • verticalVector n := by
      calc
        ∑ i, c i • v i = ∑ i, c i • verticalVector n := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          simp [hv' i]
        _ = (∑ i, c i) • verticalVector n := by
          simpa using
            (Finset.sum_smul (s := (Finset.univ : Finset (Fin k))) (f := c)
              (x := verticalVector n)).symm
        _ = lam0 • verticalVector n := rfl
    refine ⟨0, by simp, (fun i : Fin 0 => (0, 0)), lam0, (fun i : Fin 0 => 0), ?_, ?_, ?_, ?_⟩
    · intro i
      exact (Fin.elim0 i)
    · exact hlam0
    · intro i
      exact (Fin.elim0 i)
    · simp [hEq]
  ·
    have hSstar' : Sstar.Nonempty := Set.nonempty_iff_ne_empty.mpr hSstar
    rcases hSstar' with ⟨p0, hp0⟩
    let lam0 : Real := ∑ i, if v i = verticalVector n then c i else 0
    let lam : Fin k → Real := fun i => if v i = verticalVector n then 0 else c i
    let p : Fin k → (Fin n → Real) × Real :=
      fun i => if v i = verticalVector n then p0 else v i
    have hp : ∀ i, p i ∈ Sstar := by
      intro i
      by_cases hvi : v i = verticalVector n
      · simp [p, hvi, hp0]
      ·
        have hvi' : v i ∈ Sstar := by
          have hmem := hv i
          simpa [adjoinVertical, hvi] using hmem
        simp [p, hvi, hvi']
    have hlam0 : 0 ≤ lam0 := by
      refine Finset.sum_nonneg ?_
      intro i hi
      by_cases hvi : v i = verticalVector n
      · simp [hvi, hc i]
      · simp [hvi]
    have hlam : ∀ i, 0 ≤ lam i := by
      intro i
      by_cases hvi : v i = verticalVector n
      · simp [lam, hvi]
      · simp [lam, hvi, hc i]
    have hsum_lam :
        ∑ i, lam i • p i = ∑ i, (if v i = verticalVector n then 0 else c i) • v i := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      by_cases hvi : v i = verticalVector n
      · simp [lam, p, hvi]
      · simp [lam, p, hvi]
    have hsum_vert :
        ∑ i, (if v i = verticalVector n then c i else 0) • v i =
          lam0 • verticalVector n := by
      calc
        ∑ i, (if v i = verticalVector n then c i else 0) • v i =
            ∑ i, (if v i = verticalVector n then c i else 0) • verticalVector n := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              by_cases hvi : v i = verticalVector n
              · simp [hvi]
              · simp [hvi]
        _ = (∑ i, if v i = verticalVector n then c i else 0) • verticalVector n := by
              simpa using
                (Finset.sum_smul (s := (Finset.univ : Finset (Fin k)))
                  (f := fun i => if v i = verticalVector n then c i else 0)
                  (x := verticalVector n)).symm
        _ = lam0 • verticalVector n := rfl
    have hsum_split :
        ∑ i, c i • v i =
          ∑ i, (if v i = verticalVector n then c i else 0) • v i +
            ∑ i, (if v i = verticalVector n then 0 else c i) • v i := by
      have hterm :
          (fun i => c i • v i) =
            (fun i =>
              (if v i = verticalVector n then c i else 0) • v i +
                (if v i = verticalVector n then 0 else c i) • v i) := by
        funext i
        by_cases hvi : v i = verticalVector n
        · simp [hvi]
        · simp [hvi]
      simp [hterm, Finset.sum_add_distrib]
    have hEq :
        ∑ i, c i • v i = lam0 • verticalVector n + ∑ i, lam i • p i := by
      calc
        ∑ i, c i • v i =
            ∑ i, (if v i = verticalVector n then c i else 0) • v i +
              ∑ i, (if v i = verticalVector n then 0 else c i) • v i := hsum_split
        _ = lam0 • verticalVector n +
              ∑ i, (if v i = verticalVector n then 0 else c i) • v i := by
              rw [hsum_vert]
        _ = lam0 • verticalVector n + ∑ i, lam i • p i := by
              rw [hsum_lam.symm]
    refine ⟨k, le_rfl, p, lam0, lam, hp, hlam0, hlam, hEq⟩

/-- Membership in the hull of `adjoinVertical` yields a conic representation. -/
lemma exists_verticalCombination_of_mem_convexConeHull {n : Nat}
    (Sstar : Set ((Fin n → Real) × Real)) {q : (Fin n → Real) × Real}
    (hq :
      q ∈ (ConvexCone.hull Real (adjoinVertical (n := n) Sstar) :
        Set ((Fin n → Real) × Real))) :
    ∃ (m : Nat) (p : Fin m → (Fin n → Real) × Real) (lam0 : Real) (lam : Fin m → Real),
      (∀ i, p i ∈ Sstar) ∧ 0 ≤ lam0 ∧ (∀ i, 0 ≤ lam i) ∧
        q = lam0 • verticalVector n + ∑ i, lam i • p i := by
  have hmem : q ∈ coneK Sstar := Set.mem_insert_of_mem 0 hq
  rw [coneK_eq_pointedCone_hull] at hmem
  obtain ⟨k, v, hv, c, hc, hqsum⟩ := (Conic.mem_cone_iff (R := ℝ)).mp hmem
  obtain ⟨m, _, p, lam0, lam, hp, hlam0, hlam, hsum⟩ :=
    split_adjoinVertical_conicCombination Sstar v c hv hc
  exact ⟨m, p, lam0, lam, hp, hlam0, hlam, hqsum.trans hsum⟩

/-- A coordinate-height pair is in the vertical cone exactly when it is a finite
nonnegative sum of constraint pairs plus a nonnegative multiple of the vertical vector. -/
lemma mem_coneK_iff_exists_conicCombination {n : Nat} (Sstar : Set ((Fin n → Real) × Real))
    (xStar : Fin n → Real) (muStar : Real) :
    (xStar, muStar) ∈ coneK (n := n) Sstar ↔
      ∃ (m : Nat) (p : Fin m → (Fin n → Real) × Real) (lam0 : Real) (lam : Fin m → Real),
        (∀ i, p i ∈ Sstar) ∧ 0 ≤ lam0 ∧ (∀ i, 0 ≤ lam i) ∧
          (xStar, muStar) = lam0 • verticalVector n + ∑ i, lam i • p i := by
  constructor
  · intro hmem
    rw [coneK_eq_pointedCone_hull] at hmem
    obtain ⟨k, v, hv, c, hc, hqsum⟩ := (Conic.mem_cone_iff (R := ℝ)).mp hmem
    obtain ⟨m, _, p, lam0, lam, hp, hlam0, hlam, hsum⟩ :=
      split_adjoinVertical_conicCombination Sstar v c hv hc
    exact ⟨m, p, lam0, lam, hp, hlam0, hlam, hqsum.trans hsum⟩
  · rintro ⟨m, p, lam0, lam, hp, hlam0, hlam, hEq⟩
    rw [hEq]
    exact conicCombination_mem_coneK Sstar p lam0 lam hp hlam0 hlam

/-- In a vertically split conic combination, the coordinate vector is the weighted
sum of the coordinate vectors and the height bounds the weighted sum of the heights. -/
lemma conicCombination_components {n m : Nat} (xStar : Fin n → Real) (muStar : Real)
    (p : Fin m → (Fin n → Real) × Real) (lam0 : Real) (lam : Fin m → Real)
    (hlam0 : 0 ≤ lam0)
    (hEq : (xStar, muStar) = lam0 • verticalVector n + ∑ i, lam i • p i) :
    xStar = ∑ i, lam i • (p i).1 ∧ muStar ≥ ∑ i, lam i * (p i).2 := by
  have hx :
      xStar = ∑ i, lam i • (p i).1 := by
    have hx' := congrArg Prod.fst hEq
    simpa [Prod.fst_sum, verticalVector] using hx'
  have hmu :
      muStar = lam0 + ∑ i, lam i * (p i).2 := by
    have hmu' := congrArg Prod.snd hEq
    simpa [Prod.snd_sum, verticalVector, mul_comm, mul_left_comm, mul_assoc] using hmu'
  refine ⟨hx, ?_⟩
  linarith

/-- Any point of the vertical cone is a nonnegative combination of at most
`n + 1` linearly independent generators from the vertically augmented constraint set. -/
lemma exists_linIndep_conicCombination_of_mem_coneK {n : Nat}
    (Sstar : Set ((Fin n → Real) × Real)) (xStar : Fin n → Real) (muStar : Real) :
    (xStar, muStar) ∈ coneK (n := n) Sstar →
      ∃ k : Nat, k ≤ n + 1 ∧
        ∃ v : Fin k → (Fin n → Real) × Real, ∃ c : Fin k → Real,
          (∀ i, v i ∈ adjoinVertical (n := n) Sstar) ∧ (∀ i, 0 ≤ c i) ∧
            (xStar, muStar) = ∑ i, c i • v i ∧ LinearIndependent ℝ v := by
  intro hmem
  rw [coneK_eq_pointedCone_hull] at hmem
  obtain ⟨k, v, hv, hlin, hdim, c, hc, heq⟩ :=
    PointedCone.exists_linearIndependent_conicCombination hmem
  have hspan :
      Module.finrank ℝ (Submodule.span ℝ (adjoinVertical Sstar)) ≤
        Module.finrank ℝ ((Fin n → ℝ) × ℝ) := by
    simpa only [finrank_top] using
      (Submodule.finrank_mono
        (le_top : Submodule.span ℝ (adjoinVertical Sstar) ≤ ⊤))
  have hk : k ≤ n + 1 := by
    simpa only [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
      using hdim.trans hspan
  exact ⟨k, hk, v, c, hv, hc, heq, hlin⟩

/-- Any point of the vertical cone is a nonnegative combination of at most
`n + 1` generators from the vertically augmented constraint set. -/
lemma mem_coneK_imp_exists_nonnegLinearCombination_adjoinVertical_le {n : Nat}
    (Sstar : Set ((Fin n → Real) × Real)) (xStar : Fin n → Real) (muStar : Real) :
    (xStar, muStar) ∈ coneK (n := n) Sstar →
      ∃ k : Nat, k ≤ n + 1 ∧
        ∃ v : Fin k → (Fin n → Real) × Real, ∃ c : Fin k → Real,
          (∀ i, v i ∈ adjoinVertical (n := n) Sstar) ∧ (∀ i, 0 ≤ c i) ∧
            (xStar, muStar) = ∑ i, c i • v i := by
  intro hmem
  obtain ⟨k, hk, v, c, hv, hc, heq, _⟩ :=
    exists_linIndep_conicCombination_of_mem_coneK Sstar xStar muStar hmem
  exact ⟨k, hk, v, c, hv, hc, heq⟩

/-- Any point of the vertical cone in coordinate dimension `n` is a nonnegative
combination of the vertical vector and at most `n + 1` constraint pairs. -/
theorem mem_coneK_imp_exists_conicCombination_le_add_one {n : Nat}
    (Sstar : Set ((Fin n → Real) × Real)) (xStar : Fin n → Real) (muStar : Real) :
    (xStar, muStar) ∈ coneK (n := n) Sstar →
      ∃ m : Nat, m ≤ n + 1 ∧
        ∃ (p : Fin m → (Fin n → Real) × Real) (lam0 : Real) (lam : Fin m → Real),
          (∀ i, p i ∈ Sstar) ∧ 0 ≤ lam0 ∧ (∀ i, 0 ≤ lam i) ∧
            (xStar, muStar) = lam0 • verticalVector n + ∑ i, lam i • p i := by
  intro hmem
  rcases
      mem_coneK_imp_exists_nonnegLinearCombination_adjoinVertical_le (n := n) (Sstar := Sstar)
        (xStar := xStar) (muStar := muStar) hmem with
    ⟨k, hk, v, c, hv, hc, hEq⟩
  rcases
      split_adjoinVertical_conicCombination (n := n) (Sstar := Sstar) (v := v) (c := c) hv hc with
    ⟨m, hm, p, lam0, lam, hp, hlam0, hlam, hEq'⟩
  refine ⟨m, le_trans hm hk, p, lam0, lam, hp, hlam0, hlam, ?_⟩
  calc
    (xStar, muStar) = ∑ i, c i • v i := hEq
    _ = lam0 • verticalVector n + ∑ i, lam i • p i := hEq'

open scoped Matrix

/-- A feasible cone prevents a nonpositive representation of the vertical vector. -/
private lemma exists_pos_coeff_repr_vertical_of_feasible {n : Nat}
    {Sstar : Set ((Fin n → Real) × Real)} {x0 : Fin n → Real}
    (hx0 : x0 ∈ intersectionOfHalfspaces (n := n) Sstar)
    (v : Fin (n + 1) → (Fin n → Real) × Real) (a : Fin (n + 1) → Real)
    (hv : ∀ i, v i ∈ Sstar)
    (hEq : verticalVector n = ∑ i, a i • v i) :
    ∃ j, 0 < a j := by
  classical
  by_contra hpos
  have hle : ∀ i, a i ≤ 0 := by
    intro i
    by_contra hi
    exact hpos ⟨i, lt_of_not_ge hi⟩
  have hneg :
      -(verticalVector n) = ∑ i, (-a i) • v i := by
    calc
      -(verticalVector n) = -(∑ i, a i • v i) := by simp [hEq]
      _ = ∑ i, -(a i • v i) := by
        simp [Finset.sum_neg_distrib]
      _ = ∑ i, (-a i) • v i := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        simp
  have hlam : ∀ i, 0 ≤ -a i := by
    intro i
    exact neg_nonneg.mpr (hle i)
  have hineq :
      x0 ⬝ᵥ (∑ i, (-a i) • (v i).1) ≤ ∑ i, (-a i) * (v i).2 :=
    conicSum_snd_nonneg_of_mem_intersectionOfHalfspaces (n := n) (Sstar := Sstar)
      (x0 := x0) hx0 v (fun i => -a i) hv hlam
  have hfst : (∑ i, (-a i) • (v i).1) = 0 := by
    have hfst' := congrArg Prod.fst hneg
    simpa [Prod.fst_sum, verticalVector] using hfst'
  have hsnd : ∑ i, (-a i) * (v i).2 = -1 := by
    have hsnd' := congrArg Prod.snd hneg
    have hsnd'' : (-1 : Real) = ∑ i, (-a i) * (v i).2 := by
      simpa [Prod.snd_sum, verticalVector, mul_comm, mul_left_comm, mul_assoc] using hsnd'
    exact hsnd''.symm
  have hcontra : (0 : Real) ≤ -1 := by
    calc
      (0 : Real) = x0 ⬝ᵥ (∑ i, (-a i) • (v i).1) := by
        rw [hfst]
        simp
      _ ≤ ∑ i, (-a i) * (v i).2 := hineq
      _ = -1 := hsnd
  linarith

/-- Express the vertical vector using a linearly independent `(n + 1)`-tuple. -/
private lemma verticalVector_eq_sum_smul_of_linIndep {n : Nat}
    (v : Fin (n + 1) → (Fin n → Real) × Real) (hv : LinearIndependent ℝ v) :
    ∃ a : Fin (n + 1) → Real, verticalVector n = ∑ i, a i • v i := by
  classical
  have hcard : Fintype.card (Fin (n + 1)) = Module.finrank Real ((Fin n → Real) × Real) := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self, Fintype.card_fin]
  let b : Module.Basis (Fin (n + 1)) Real ((Fin n → Real) × Real) :=
    basisOfLinearIndependentOfCardEqFinrank hv hcard
  refine ⟨fun i => (b.repr (verticalVector n)) i, ?_⟩
  have hsum := (Module.Basis.sum_repr b (verticalVector n))
  simpa [b, coe_basisOfLinearIndependentOfCardEqFinrank] using hsum.symm

/-- Shift a linearly independent conic sum along the vertical vector to zero a coefficient. -/
private lemma reduce_linIndep_Sstar_rep_by_vertical_shift {n : Nat}
    {Sstar : Set ((Fin n → Real) × Real)} {x0 : Fin n → Real}
    (hx0 : x0 ∈ intersectionOfHalfspaces (n := n) Sstar)
    (v : Fin (n + 1) → (Fin n → Real) × Real) (hlin : LinearIndependent ℝ v)
    (hvS : ∀ i, v i ∈ Sstar) (c : Fin (n + 1) → Real) (hc : ∀ i, 0 ≤ c i) :
    ∃ (δ : Real), ∃ (c' : Fin (n + 1) → Real), ∃ j,
      0 ≤ δ ∧ (∀ i, 0 ≤ c' i) ∧ c' j = 0 ∧
        (∑ i, c i • v i) = δ • verticalVector n + ∑ i, c' i • v i := by
  classical
  rcases verticalVector_eq_sum_smul_of_linIndep (n := n) v hlin with ⟨a, hVert⟩
  rcases
      exists_pos_coeff_repr_vertical_of_feasible (n := n) (Sstar := Sstar) (x0 := x0) hx0 v a
        hvS hVert with ⟨j0, hj0⟩
  let s : Finset (Fin (n + 1)) := Finset.univ.filter fun i => 0 < a i
  have hs : s.Nonempty := by
    refine ⟨j0, ?_⟩
    simp [s, hj0]
  rcases Finset.exists_min_image s (fun i => c i / a i) hs with ⟨j, hjmem, hjmin⟩
  have hjpos : 0 < a j := by
    have hjmem' : j ∈ Finset.univ ∧ 0 < a j := by
      simpa [s] using hjmem
    exact hjmem'.2
  let δ : Real := c j / a j
  let c' : Fin (n + 1) → Real := fun i => c i - δ * a i
  have hδ : 0 ≤ δ := by
    exact div_nonneg (hc j) (le_of_lt hjpos)
  have hc' : ∀ i, 0 ≤ c' i := by
    intro i
    by_cases hi : 0 < a i
    ·
      have his : i ∈ s := by
        simp [s, hi]
      have hmin : δ ≤ c i / a i := by
        simpa [δ] using hjmin i his
      have hmul : δ * a i ≤ (c i / a i) * a i :=
        mul_le_mul_of_nonneg_right hmin (le_of_lt hi)
      have hdiv : (c i / a i) * a i = c i := by
        have hne : a i ≠ 0 := ne_of_gt hi
        field_simp [hne]
      have hmul' : δ * a i ≤ c i := by
        simpa [hdiv] using hmul
      exact sub_nonneg.mpr hmul'
    ·
      have hnonpos : a i ≤ 0 := le_of_not_gt hi
      have hmul : δ * a i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hδ hnonpos
      linarith [hc i, hmul]
  have hzero : c' j = 0 := by
    have hne : a j ≠ 0 := ne_of_gt hjpos
    have hzero' : c j - (c j / a j) * a j = (0 : Real) := by
      field_simp [hne]
      ring
    simpa [c', δ] using hzero'
  have hdelta_vert : δ • verticalVector n = ∑ i, (δ * a i) • v i := by
    calc
      δ • verticalVector n = δ • (∑ i, a i • v i) := by simp [hVert]
      _ = ∑ i, δ • (a i • v i) := by
        simpa using
          (Finset.smul_sum (r := δ) (s := (Finset.univ : Finset (Fin (n + 1))))
            (f := fun i => a i • v i))
      _ = ∑ i, (δ * a i) • v i := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        simp [smul_smul, mul_comm]
  have hsum :
      (∑ i, c i • v i) = δ • verticalVector n + ∑ i, c' i • v i := by
    calc
      ∑ i, c i • v i =
          ∑ i, (δ * a i + (c i - δ * a i)) • v i := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            have hci : δ * a i + (c i - δ * a i) = c i := by ring
            rw [hci]
      _ = ∑ i, (δ * a i) • v i + ∑ i, (c i - δ * a i) • v i := by
            calc
              ∑ i, (δ * a i + (c i - δ * a i)) • v i =
                  ∑ i, ((δ * a i) • v i + (c i - δ * a i) • v i) := by
                    refine Finset.sum_congr rfl ?_
                    intro i hi
                    simpa using
                      (add_smul (δ * a i) (c i - δ * a i) (v i))
              _ = ∑ i, (δ * a i) • v i + ∑ i, (c i - δ * a i) • v i := by
                    simp [Finset.sum_add_distrib]
      _ = δ • verticalVector n + ∑ i, c' i • v i := by
            simp [hdelta_vert.symm, c']
  exact ⟨δ, c', j, hδ, hc', hzero, hsum⟩

/-- For a feasible system in dimension `n`, every point in its vertical cone is a nonnegative
combination of at most `n` constraint pairs and the vertical unit vector. -/
theorem mem_coneK_imp_exists_conicCombination_le {n : Nat}
    (Sstar : Set ((Fin n → Real) × Real)) (xStar : Fin n → Real) (muStar : Real)
    (hC_ne : intersectionOfHalfspaces (n := n) Sstar ≠ (∅ : Set (Fin n → Real))) :
    (xStar, muStar) ∈ coneK (n := n) Sstar →
      ∃ m : Nat, m ≤ n ∧
        ∃ (p : Fin m → (Fin n → Real) × Real) (lam0 : Real) (lam : Fin m → Real),
          (∀ i, p i ∈ Sstar) ∧ 0 ≤ lam0 ∧ (∀ i, 0 ≤ lam i) ∧
            (xStar, muStar) = lam0 • verticalVector n + ∑ i, lam i • p i := by
  intro hmem
  have hC_nonempty :
      (intersectionOfHalfspaces (n := n) Sstar).Nonempty := by
    exact Set.nonempty_iff_ne_empty.mpr hC_ne
  rcases hC_nonempty with ⟨x0, hx0⟩
  rcases
      exists_linIndep_conicCombination_of_mem_coneK (n := n)
        (Sstar := Sstar) (xStar := xStar) (muStar := muStar) hmem with
    ⟨k, hk, v, c, hv, hc, hEq, hlin⟩
  by_cases hk' : k ≤ n
  ·
    rcases
        split_adjoinVertical_conicCombination (n := n) (Sstar := Sstar) (v := v) (c := c) hv hc with
      ⟨m, hm, p, lam0, lam, hp, hlam0, hlam, hEq'⟩
    refine ⟨m, le_trans hm hk', p, lam0, lam, hp, hlam0, hlam, ?_⟩
    calc
      (xStar, muStar) = ∑ i, c i • v i := hEq
      _ = lam0 • verticalVector n + ∑ i, lam i • p i := hEq'
  ·
    have hk_lt : n < k := lt_of_not_ge hk'
    have hk_ge : n + 1 ≤ k := Nat.succ_le_iff.mpr hk_lt
    have hk_eq : k = n + 1 := le_antisymm hk hk_ge
    subst hk_eq
    classical
    by_cases hvert : ∃ j, v j = verticalVector n
    ·
      rcases hvert with ⟨j, hvj⟩
      refine ⟨n, le_rfl, (fun i => v (j.succAbove i)), c j,
        (fun i => c (j.succAbove i)), ?_, ?_, ?_, ?_⟩
      ·
        intro i
        have hmem := hv (j.succAbove i)
        have hne : v (j.succAbove i) ≠ verticalVector n := by
          intro hEqv
          have hidx : j.succAbove i = j := by
            exact (hlin.injective (by simpa [hvj] using hEqv))
          exact (Fin.succAbove_ne j i) hidx
        have hmem' :
            v (j.succAbove i) = verticalVector n ∨ v (j.succAbove i) ∈ Sstar := by
          simpa [adjoinVertical, Set.union_comm] using hmem
        rcases hmem' with hmemV | hmemS
        · exact (hne hmemV).elim
        · exact hmemS
      · exact hc j
      · intro i
        exact hc (j.succAbove i)
      ·
        calc
          (xStar, muStar) = ∑ i, c i • v i := hEq
          _ = c j • v j + ∑ i, c (j.succAbove i) • v (j.succAbove i) := by
                simpa using (Fin.sum_univ_succAbove (f := fun i => c i • v i) j)
          _ = c j • verticalVector n + ∑ i, c (j.succAbove i) • v (j.succAbove i) := by
                simp [hvj]
    ·
      have hvS : ∀ i, v i ∈ Sstar := by
        intro i
        have hmem := hv i
        have hmem' : v i = verticalVector n ∨ v i ∈ Sstar := by
          simpa [adjoinVertical, Set.union_comm] using hmem
        rcases hmem' with hmemV | hmemS
        · exact (hvert ⟨i, hmemV⟩).elim
        · exact hmemS
      rcases
          reduce_linIndep_Sstar_rep_by_vertical_shift (n := n) (Sstar := Sstar) (x0 := x0) hx0 v
            hlin hvS c hc with
        ⟨δ, c', j, hδ, hc', hzero, hshift⟩
      rcases
          Conic.exists_shorter_sum_smul_of_coeff_eq_zero (T := Sstar) v c' hvS hc' rfl j hzero with
        ⟨p', lam', hp', hlam', hsum⟩
      refine ⟨n, le_rfl, p', δ, lam', hp', hδ, hlam', ?_⟩
      calc
        (xStar, muStar) = ∑ i, c i • v i := hEq
        _ = δ • verticalVector n + ∑ i, c' i • v i := hshift
        _ = δ • verticalVector n + ∑ i, lam' i • p' i := by simp [hsum]

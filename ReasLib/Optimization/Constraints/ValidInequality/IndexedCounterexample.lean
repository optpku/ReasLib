/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.ValidInequality.Indexed
public import Mathlib.Data.Fin.VecNotation
import ReasLib.Analysis.Convex.Cone.VerticalCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A counterexample to finite certificates for indexed inequalities

The homogeneous rows `(t, t²)` for `t ∈ [0, 1]` have compact range and define
the feasible wedge `x₀ ≤ 0`, `x₀ + x₁ ≤ 0), which has nonempty interior.
The valid inequality `x₀ ≤ 0` has normal `(1, 0)), which no finite nonnegative
combination of the rows represents. In the corresponding vertical cone construction,
the lifted target lies in the closure of the cone and outside the cone itself.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 22.
-/

public section

open scoped BigOperators Pointwise
open Topology

namespace IndexedHomogeneousCounterexample

/-- The rows of the homogeneous parabola system are parametrized by
`t ↦ (t, t²)` for `t ∈ [0, 1]`. -/
@[expose] def row (t : Set.Icc (0 : ℝ) 1) : Fin 2 → ℝ :=
  ![(t : ℝ), (t : ℝ) ^ 2]

/-- The normal `(1, 0)` defines the inequality on the first coordinate. -/
@[expose] def target : Fin 2 → ℝ :=
  ![(1 : ℝ), (0 : ℝ)]

/-- The row at `t` acts on `x` by `t * x 0 + t² * x 1`. -/
lemma row_dotProduct
    (t : Set.Icc (0 : ℝ) 1) (x : Fin 2 → ℝ) :
    dotProduct (row t) x =
      (t : ℝ) * x 0 + (t : ℝ) ^ 2 * x 1 := by
  -- Expand the two coordinates of the counterexample row explicitly.
  simp [row, dotProduct, Fin.sum_univ_two]

/-- The target normal `(1, 0)` reads off the first coordinate. -/
lemma target_dotProduct
    (x : Fin 2 → ℝ) :
    dotProduct target x = x 0 := by
  -- The second coordinate of the target vector vanishes.
  simp [target, dotProduct, Fin.sum_univ_two]

/-- The parabola segment `t ↦ (t, t²)` on `[0, 1]` has closed and bounded
range because it is the continuous image of a compact interval. -/
lemma range_closed_bounded :
    IsClosed (Set.range row) ∧
      Bornology.IsBounded (Set.range row) := by
  let g : ℝ → (Fin 2 → ℝ) := fun t => ![t, t ^ 2]
  have hrange :
      Set.range row = g '' Set.Icc (0 : ℝ) 1 := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.2, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
  have hcont : Continuous g := by
    -- Continuity is coordinatewise: `t` and `t^2` are continuous on `ℝ`.
    refine continuous_pi ?_
    intro i
    fin_cases i
    · change Continuous (fun a : ℝ => a)
      exact continuous_id
    · change Continuous (fun a : ℝ => a ^ 2)
      exact continuous_id.pow 2
  have hcompact : IsCompact (g '' Set.Icc (0 : ℝ) 1) := isCompact_Icc.image hcont
  constructor
  · -- Closedness follows from compactness of the image.
    simpa [hrange] using hcompact.isClosed
  · -- Boundedness is another compactness consequence.
    simpa [hrange] using hcompact.isBounded

/-- The homogeneous inequalities for the parabola rows define the wedge
`x 0 ≤ 0` and `x 0 + x 1 ≤ 0`. -/
lemma feasible_iff
    (x : Fin 2 → ℝ) :
    (∀ t : Set.Icc (0 : ℝ) 1,
        dotProduct (row t) x ≤ 0) ↔
      x 0 ≤ 0 ∧ x 0 + x 1 ≤ 0 := by
  constructor
  · intro hx
    have hsum : x 0 + x 1 ≤ 0 := by
      have h1 : dotProduct
          (row ⟨1, by constructor <;> norm_num⟩) x ≤ 0 :=
        hx ⟨1, by constructor <;> norm_num⟩
      simpa [row, dotProduct, Fin.sum_univ_two] using h1
    have hx0_nonpos : x 0 ≤ 0 := by
      by_contra hx0_nonpos
      have hx0_pos : 0 < x 0 := by linarith
      have hx1_neg : x 1 < 0 := by linarith
      have hx1_ne : x 1 ≠ 0 := ne_of_lt hx1_neg
      let t : ℝ := -x 0 / (2 * x 1)
      have ht_pos : 0 < t := by
        -- The witness parameter is positive because both numerator and denominator are negative.
        dsimp [t]
        have hnum : -x 0 < 0 := by linarith
        have hden : 2 * x 1 < 0 := by linarith
        exact div_pos_of_neg_of_neg hnum hden
      have ht_le_one : t ≤ 1 := by
        -- The inequality at `t = 1` ensures this witness still lies in `[0, 1]`.
        dsimp [t]
        have hden : 2 * x 1 < 0 := by linarith
        have haux : (1 : ℝ) * (2 * x 1) ≤ -x 0 := by linarith
        exact (div_le_iff_of_neg hden).2 haux
      have hineq :
          dotProduct
              (row ⟨t, ⟨le_of_lt ht_pos, ht_le_one⟩⟩) x ≤ 0 :=
        hx ⟨t, ⟨le_of_lt ht_pos, ht_le_one⟩⟩
      have ht_mul : t * x 1 = -x 0 / 2 := by
        -- Multiplying the chosen `t` by `x₁` cancels the denominator.
        dsimp [t]
        field_simp [hx1_ne]
      have hrewrite : t * x 0 + t ^ 2 * x 1 = t * (x 0 / 2) := by
        calc
          t * x 0 + t ^ 2 * x 1 = t * x 0 + t * (t * x 1) := by ring
          _ = t * x 0 + t * (-x 0 / 2) := by rw [ht_mul]
          _ = t * (x 0 / 2) := by ring
      have hpositive : 0 < t * x 0 + t ^ 2 * x 1 := by
        -- The chosen parameter makes the bracket equal to `x₀ / 2`, which is positive.
        rw [hrewrite]
        have hx0_half_pos : 0 < x 0 / 2 := by linarith
        exact mul_pos ht_pos hx0_half_pos
      have : ¬ t * x 0 + t ^ 2 * x 1 ≤ 0 := by linarith
      rw [row_dotProduct] at hineq
      exact this hineq
    exact ⟨hx0_nonpos, hsum⟩
  · rintro ⟨hx0_nonpos, hsum⟩ t
    -- Rewrite the quadratic expression as a nonnegative combination of two known
    -- nonpositive quantities.
    have ht_nonneg : 0 ≤ (t : ℝ) := t.2.1
    have ht_le_one : (t : ℝ) ≤ 1 := t.2.2
    have hmix :
        x 0 + (t : ℝ) * x 1 ≤ 0 := by
      have hterm0 : (1 - (t : ℝ)) * x 0 ≤ 0 := by
        have h01 : 0 ≤ 1 - (t : ℝ) := by linarith
        exact mul_nonpos_of_nonneg_of_nonpos h01 hx0_nonpos
      have hterm1 : (t : ℝ) * (x 0 + x 1) ≤ 0 := by
        exact mul_nonpos_of_nonneg_of_nonpos ht_nonneg hsum
      have hcomb : (1 - (t : ℝ)) * x 0 + (t : ℝ) * (x 0 + x 1) ≤ 0 := by
        exact add_nonpos hterm0 hterm1
      have hrewrite :
          (1 - (t : ℝ)) * x 0 + (t : ℝ) * (x 0 + x 1) = x 0 + (t : ℝ) * x 1 := by
        ring
      rw [hrewrite] at hcomb
      exact hcomb
    have hineq :
        (t : ℝ) * x 0 + (t : ℝ) ^ 2 * x 1 ≤ 0 := by
      have hscaled : (t : ℝ) * (x 0 + (t : ℝ) * x 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ht_nonneg hmix
      simpa [pow_two, mul_add, mul_assoc, mul_left_comm, mul_comm] using hscaled
    rw [row_dotProduct]
    exact hineq

/-- The parabola system has nonempty feasible interior because its feasible
set contains the open wedge `x 0 < 0` and `x 0 + x 1 < 0`. -/
lemma interior_nonempty :
    (interior
      {x : Fin 2 → ℝ |
        ∀ t : Set.Icc (0 : ℝ) 1,
          dotProduct (row t) x ≤ 0}).Nonempty := by
  let U : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | x 0 < 0 ∧ x 0 + x 1 < 0}
  let xbar : Fin 2 → ℝ := ![-(1 : ℝ), (0 : ℝ)]
  have hU_open : IsOpen U := by
    -- Both strict inequalities are open conditions on `ℝ^2`.
    change IsOpen ({x : Fin 2 → ℝ | x 0 < 0} ∩ {x : Fin 2 → ℝ | x 0 + x 1 < 0})
    exact
      (isOpen_lt (continuous_apply 0) continuous_const).inter
        (isOpen_lt ((continuous_apply 0).add (continuous_apply 1)) continuous_const)
  have hxbar_mem : xbar ∈ U := by
    simp [U, xbar]
  have hU_subset :
      U ⊆
        {x : Fin 2 → ℝ |
          ∀ t : Set.Icc (0 : ℝ) 1,
            dotProduct (row t) x ≤ 0} := by
    intro x hxU
    have hx0_nonpos : x 0 ≤ 0 := by linarith [hxU.1]
    have hsum : x 0 + x 1 ≤ 0 := by linarith [hxU.2]
    exact (feasible_iff x).2 ⟨hx0_nonpos, hsum⟩
  -- The open wedge sits inside the feasible set, so the feasible set has interior.
  refine ⟨xbar, mem_interior_iff_mem_nhds.mpr ?_⟩
  exact Filter.mem_of_superset (hU_open.mem_nhds hxbar_mem) hU_subset

/-- Every point feasible for the parabola system satisfies the target inequality
`x 0 ≤ 0`. -/
lemma consequence :
    ∀ ⦃x : Fin 2 → ℝ⦄,
      (∀ t : Set.Icc (0 : ℝ) 1,
        dotProduct (row t) x ≤ 0) →
        dotProduct target x ≤ 0 := by
  intro x hx
  -- The feasibility characterization identifies the first coordinate as nonpositive.
  have hx0_nonpos : x 0 ≤ 0 := (feasible_iff x).1 hx |>.1
  calc
    dotProduct target x = x 0 :=
      target_dotProduct x
    _ ≤ 0 := hx0_nonpos

/-- No finitely supported nonnegative combination of the parabola rows
equals the target normal `(1, 0)`. -/
lemma no_finsupp_certificate :
    ¬ ∃ l : Set.Icc (0 : ℝ) 1 →₀ ℝ,
        (∀ t, 0 ≤ l t) ∧
          target =
            l.sum (fun t c => c • row t) := by
  rintro ⟨l, hl_nonneg, hsum⟩
  have hcoord1 :
      Finset.sum l.support (fun t => l t * ((t : ℝ) ^ 2)) = 0 := by
    -- The second coordinate of the vector identity forces the quadratic sum to vanish.
    have h1 := congrArg (fun v : Fin 2 → ℝ => v 1) hsum
    simpa [target,
      row, Finsupp.sum, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] using h1.symm
  have hquad_nonneg : ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ l t * ((t : ℝ) ^ 2) := by
    intro t
    exact mul_nonneg (hl_nonneg t) (sq_nonneg (t : ℝ))
  have hlin_zero : ∀ t : Set.Icc (0 : ℝ) 1, l t * (t : ℝ) = 0 := by
    intro t
    by_cases ht : t ∈ l.support
    · have ht_le_sum :
          l t * ((t : ℝ) ^ 2) ≤ Finset.sum l.support (fun j => l j * ((j : ℝ) ^ 2)) := by
        exact Finset.single_le_sum (fun j hj => hquad_nonneg j) ht
      have ht_zero_term : l t * ((t : ℝ) ^ 2) = 0 := by
        -- A nonnegative summand in a zero total sum must itself be zero.
        refine le_antisymm ?_ (hquad_nonneg t)
        rw [hcoord1] at ht_le_sum
        exact ht_le_sum
      rcases mul_eq_zero.mp ht_zero_term with ht_coeff | ht_sq
      · simp [ht_coeff]
      · have ht_real : (t : ℝ) = 0 := sq_eq_zero_iff.mp ht_sq
        simp [ht_real]
    · have hl_zero : l t = 0 := Finsupp.notMem_support_iff.mp ht
      -- Outside the support, the linear term already vanishes.
      simp [hl_zero]
  have hcoord0 :
      Finset.sum l.support (fun t => l t * (t : ℝ)) = 1 := by
    -- The first coordinate of the same vector identity says the linear sum must equal `1`.
    have h0 := congrArg (fun v : Fin 2 → ℝ => v 0) hsum
    simpa [target,
      row, Finsupp.sum, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] using h0.symm
  have hcoord0_zero :
      Finset.sum l.support (fun t => l t * (t : ℝ)) = 0 := by
    -- But every linear term vanishes because the quadratic-coordinate identity forced
    -- every supported row to have zero coefficient or zero parameter.
    refine Finset.sum_eq_zero ?_
    intro t ht
    exact hlin_zero t
  linarith

/-- A finite list of nonnegative row weights representing the target normal
yields finitely supported nonnegative weights by summing repeated indices. -/
private lemma finite_certificate_to_finsupp
    {m : ℕ} {indices : Fin m → Set.Icc (0 : ℝ) 1} {coeffs : Fin m → ℝ}
    (hcoeffs_nonneg : ∀ k, 0 ≤ coeffs k)
    (hsum :
      target =
        ∑ k, coeffs k • row (indices k)) :
    ∃ l : Set.Icc (0 : ℝ) 1 →₀ ℝ,
      (∀ t, 0 ≤ l t) ∧
        target =
          l.sum (fun t c => c • row t) := by
  rcases
      Finsupp.exists_nonneg_of_fin_row_weights
        (m := m) (n := 2) (idx := indices) (lam := coeffs) hcoeffs_nonneg
        (a := row) (α := fun _ => (0 : ℝ)) with
    ⟨l, hl_nonneg, hrows, _⟩
  refine ⟨l, hl_nonneg, ?_⟩
  -- Replace the finite list of rows by the equivalent finitely supported sum.
  calc
    target
        = ∑ k, coeffs k • row (indices k) := hsum
    _ = l.sum (fun t c => c • row t) := by
      symm
      exact hrows

/-- No finite nonnegative combination of the parabola rows represents the
target normal `(1, 0)`, even with arbitrary list length. -/
lemma no_finite_certificate :
    ¬ ∃ m : ℕ,
        ∃ indices : Fin m → Set.Icc (0 : ℝ) 1,
          ∃ coeffs : Fin m → ℝ,
            (∀ k, 0 ≤ coeffs k) ∧
              target =
                ∑ k, coeffs k • row (indices k) := by
  rintro ⟨m, indices, coeffs, hcoeffs_nonneg, hsum⟩
  rcases
      finite_certificate_to_finsupp
        hcoeffs_nonneg hsum with
    ⟨l, hl_nonneg, hlsum⟩
  -- The stronger `Finsupp` obstruction rules out every finite list certificate at once.
  exact no_finsupp_certificate ⟨l, hl_nonneg, hlsum⟩

/-- The target normal `(1, 0)` is not a nonnegative combination of at most
two rows `(t, t²)` with `t ∈ [0, 1]`. -/
lemma no_bounded_certificate :
    ¬ ∃ m : ℕ, m ≤ 2 ∧
        ∃ indices : Fin m → Set.Icc (0 : ℝ) 1,
          ∃ coeffs : Fin m → ℝ,
            (∀ k, 0 ≤ coeffs k) ∧
              target =
                ∑ k, coeffs k • row (indices k) := by
  rintro ⟨m, _, indices, coeffs, hcoeffs, hsum⟩
  exact no_finite_certificate ⟨m, indices, coeffs, hcoeffs, hsum⟩

/-- The origin satisfies every inequality in the homogeneous parabola system. -/
private lemma zero_feasible :
    ∃ x : Fin 2 → ℝ,
      ∀ t : Set.Icc (0 : ℝ) 1,
        dotProduct (row t) x ≤ 0 := by
  refine ⟨0, ?_⟩
  intro t
  -- Evaluating the homogeneous inequalities at the zero vector gives equality.
  simp [row_dotProduct]

/-- The lifted target pair lies in the closure of the vertical cone generated
by the zero-lifted parabola rows, since the target inequality is valid. -/
lemma target_mem_closure_coneK :
    (target, (0 : ℝ)) ∈
      closure
        (coneK (n := 2)
          (Set.range fun t => (row t, (0 : ℝ)))) := by
  -- Apply the closure criterion with homogeneous bounds `α t = 0`.
  refine
    is_valid_inequality.mem_closure_coneK_of_indexed
      (a₀ := target) (α₀ := 0)
      (a := row) (α := fun _ => (0 : ℝ)) ?_ ?_ ?_
  · intro hzero
    -- The first coordinate of `(1, 0)` shows that the target vector is nonzero.
    have hcoord := congrArg (fun v : Fin 2 → ℝ => v 0) hzero
    norm_num [target] at hcoord
  · exact zero_feasible
  · -- The already proved consequence lemma is exactly the required implication.
    exact consequence

/-- The lifted target pair is outside the vertical cone. A conic representation
would give a finite nonnegative certificate for `(1, 0)`. -/
lemma target_not_mem_coneK :
    (target, (0 : ℝ)) ∉
      coneK (n := 2)
        (Set.range fun t => (row t, (0 : ℝ))) := by
  intro hmem
  rcases
      (mem_coneK_iff_exists_conicCombination
        (Sstar := Set.range fun t => (row t, (0 : ℝ)))
        (xStar := target) (muStar := (0 : ℝ))).1 hmem with
    ⟨m, p, lam0, lam, hp, hlam0, hlam, hEq⟩
  choose indices hindices using hp
  have hx :
      target =
        ∑ k : Fin m, lam k • row (indices k) := by
    -- Read the first `ℝ²` component of the conic representation after unpacking each lifted row.
    have hx0 :=
      (conicCombination_components
        (n := 2) (xStar := target) (muStar := (0 : ℝ))
        (p := p) (lam0 := lam0) (lam := lam) hlam0 hEq).1
    calc
      target = ∑ k : Fin m, lam k • (p k).1 := hx0
      _ = ∑ k : Fin m, lam k • row (indices k) := by
            refine Finset.sum_congr rfl ?_
            intro k hk
            have hk_eq : p k = (row (indices k), (0 : ℝ)) := by
              simpa using (hindices k).symm
            simp [hk_eq]
  -- The resulting finite certificate contradicts the quadratic-coordinate obstruction.
  exact
    no_finite_certificate
      ⟨m, indices, lam, hlam, hx⟩

/-- The vertical cone of the zero-lifted parabola rows is not closed, although
the parametrized row range is compact. -/
lemma coneK_not_closed :
    ¬ IsClosed
      (coneK (n := 2)
        (Set.range fun t => (row t, (0 : ℝ)))) := by
  intro hclosed
  have hmem :
      (target, (0 : ℝ)) ∈
        coneK (n := 2)
          (Set.range fun t => (row t, (0 : ℝ))) := by
    -- A closed cone equals its closure, so the closure witness upgrades to actual membership.
    simpa [hclosed.closure_eq] using
      target_mem_closure_coneK
  -- That upgraded membership contradicts the earlier no-certificate obstruction.
  exact target_not_mem_coneK hmem

/-- The parabola rows have closed bounded range and a feasible set with nonempty
interior. The target is valid and has no certificate with at most two rows. -/
lemma consequence_without_certificate :
    (interior
      {x : Fin 2 → ℝ |
        ∀ t : Set.Icc (0 : ℝ) 1,
          dotProduct (row t) x ≤ 0}).Nonempty ∧
      IsClosed (Set.range row) ∧
        Bornology.IsBounded (Set.range row) ∧
          ((∀ ⦃x : Fin 2 → ℝ⦄,
              (∀ t : Set.Icc (0 : ℝ) 1,
                dotProduct (row t) x ≤ 0) →
                  dotProduct target x ≤ 0) ∧
            ¬ ∃ m : ℕ, m ≤ 2 ∧
              ∃ indices : Fin m → Set.Icc (0 : ℝ) 1,
                ∃ coeffs : Fin m → ℝ,
                  (∀ k, 0 ≤ coeffs k) ∧
                    target =
                      ∑ k, coeffs k • row (indices k)) := by
  rcases range_closed_bounded with ⟨hclosed, hbounded⟩
  refine ⟨interior_nonempty, hclosed, hbounded, ?_⟩
  -- Package the true forward consequence together with the already disproved certificate side.
  exact ⟨consequence,
    no_bounded_certificate⟩

/-- Closedness and boundedness of the row range and nonempty feasible interior
do not suffice for the dimension-bounded homogeneous certificate equivalence
when the zero row is allowed. -/
lemma not_forall_of_closed_bounded :
    ¬ (
      ∀ {I : Type} {n : ℕ} (a₀ : Fin n → ℝ) (a : I → (Fin n → ℝ)),
        (interior {x : Fin n → ℝ | ∀ i, dotProduct (a i) x ≤ 0}).Nonempty →
          IsClosed (Set.range a) →
            Bornology.IsBounded (Set.range a) →
              ((∀ ⦃x : Fin n → ℝ⦄,
                (∀ i, dotProduct (a i) x ≤ 0) → dotProduct a₀ x ≤ 0) ↔
                ∃ m : ℕ, m ≤ n ∧
                  ∃ indices : Fin m → I,
                    ∃ coeffs : Fin m → ℝ,
                      (∀ k, 0 ≤ coeffs k) ∧ a₀ = ∑ k, coeffs k • a (indices k))
    ) := by
  intro hschema
  rcases consequence_without_certificate with
    ⟨hinterior, hclosed, hbounded, hconsequence, hnoCertificate⟩
  have hiff :=
      hschema (I := Set.Icc (0 : ℝ) 1) (n := 2)
        target
        row
        hinterior hclosed hbounded
  have hcertificate :
      ∃ m : ℕ, m ≤ 2 ∧
        ∃ indices : Fin m → Set.Icc (0 : ℝ) 1,
          ∃ coeffs : Fin m → ℝ,
            (∀ k, 0 ≤ coeffs k) ∧
              target =
                ∑ k, coeffs k • row (indices k) :=
    hiff.1 hconsequence
  exact hnoCertificate hcertificate

/-- Validity of the parabola target does not imply a nonnegative certificate
with at most two rows. -/
private lemma not_forward :
    ¬ (
      (∀ ⦃x : Fin 2 → ℝ⦄,
        (∀ t : Set.Icc (0 : ℝ) 1,
          dotProduct (row t) x ≤ 0) →
            dotProduct target x ≤ 0) →
        ∃ m : ℕ, m ≤ 2 ∧
          ∃ indices : Fin m → Set.Icc (0 : ℝ) 1,
            ∃ coeffs : Fin m → ℝ,
              (∀ k, 0 ≤ coeffs k) ∧
                target =
                  ∑ k, coeffs k • row (indices k)
    ) := by
  rcases consequence_without_certificate with
    ⟨_, _, _, hconsequence, hnoCertificate⟩
  intro hforward
  -- Feed the already proved valid consequence into the claimed forward direction.
  have hcertificate :
      ∃ m : ℕ, m ≤ 2 ∧
        ∃ indices : Fin m → Set.Icc (0 : ℝ) 1,
          ∃ coeffs : Fin m → ℝ,
            (∀ k, 0 ≤ coeffs k) ∧
              target =
                ∑ k, coeffs k • row (indices k) :=
    hforward hconsequence
  -- The quadratic-coordinate argument rules out every such certificate.
  exact hnoCertificate hcertificate

/-- Validity of the parabola target is not equivalent to the existence of a
nonnegative certificate with at most two rows. -/
lemma not_certificate_iff :
    ¬ (
      (∀ ⦃x : Fin 2 → ℝ⦄,
        (∀ t : Set.Icc (0 : ℝ) 1,
          dotProduct (row t) x ≤ 0) →
            dotProduct target x ≤ 0) ↔
        ∃ m : ℕ, m ≤ 2 ∧
          ∃ indices : Fin m → Set.Icc (0 : ℝ) 1,
            ∃ coeffs : Fin m → ℝ,
              (∀ k, 0 ≤ coeffs k) ∧
                target =
                  ∑ k, coeffs k • row (indices k)
    ) := by
  intro hiff
  -- A true biconditional would in particular supply the failed forward implication.
  exact not_forward hiff.1

/-- The parabola rows have closed bounded range and nonempty feasible interior,
and the target certificate biconditional fails. -/
private lemma hypotheses_and_not_iff :
    (interior
      {x : Fin 2 → ℝ |
        ∀ t : Set.Icc (0 : ℝ) 1,
          dotProduct (row t) x ≤ 0}).Nonempty ∧
      IsClosed (Set.range row) ∧
        Bornology.IsBounded (Set.range row) ∧
          ¬ (
            (∀ ⦃x : Fin 2 → ℝ⦄,
              (∀ t : Set.Icc (0 : ℝ) 1,
                dotProduct (row t) x ≤ 0) →
                  dotProduct target x ≤ 0) ↔
              ∃ m : ℕ, m ≤ 2 ∧
                ∃ indices : Fin m → Set.Icc (0 : ℝ) 1,
                  ∃ coeffs : Fin m → ℝ,
                    (∀ k, 0 ≤ coeffs k) ∧
                      target =
                        ∑ k, coeffs k • row (indices k)
          ) := by
  rcases range_closed_bounded with ⟨hclosed, hbounded⟩
  refine ⟨interior_nonempty, hclosed, hbounded, ?_⟩
  -- Reuse the isolated failure of the forward implication in the specialized counterexample.
  exact not_certificate_iff

/-- For the parabola system, the stated interior and range conditions do not
imply the biconditional between validity and a certificate with at most two rows. -/
private lemma not_specialized_implication :
    ¬ ((interior
      {x : Fin 2 → ℝ |
        ∀ t : Set.Icc (0 : ℝ) 1,
          dotProduct (row t) x ≤ 0}).Nonempty →
      IsClosed (Set.range row) →
      Bornology.IsBounded (Set.range row) →
      ((∀ ⦃x : Fin 2 → ℝ⦄,
          (∀ t : Set.Icc (0 : ℝ) 1,
            dotProduct (row t) x ≤ 0) →
              dotProduct target x ≤ 0) ↔
        ∃ m : ℕ, m ≤ 2 ∧
          ∃ indices : Fin m → Set.Icc (0 : ℝ) 1,
            ∃ coeffs : Fin m → ℝ,
              (∀ k, 0 ≤ coeffs k) ∧
                target =
                  ∑ k, coeffs k • row (indices k))) := by
  intro hspecialized
  rcases hypotheses_and_not_iff with
    ⟨hinterior, hclosed, hbounded, hnot⟩
  -- Feeding the packaged hypotheses into the specialized implication contradicts the
  -- already proved failure of the biconditional.
  exact hnot (hspecialized hinterior hclosed hbounded)

/-- Allowing arbitrary finite list lengths still does not give a homogeneous
certificate equivalence for all closed bounded row ranges and feasible sets
with nonempty interior, because the parabola target has no finite certificate. -/
lemma not_forall_without_row_bound :
    ¬ (
      ∀ {I : Type} {n : ℕ} (a₀ : Fin n → ℝ) (a : I → (Fin n → ℝ)),
        (interior {x : Fin n → ℝ | ∀ i, dotProduct (a i) x ≤ 0}).Nonempty →
          IsClosed (Set.range a) →
            Bornology.IsBounded (Set.range a) →
              ((∀ ⦃x : Fin n → ℝ⦄,
                  (∀ i, dotProduct (a i) x ≤ 0) → dotProduct a₀ x ≤ 0) ↔
                ∃ m : ℕ,
                  ∃ indices : Fin m → I,
                    ∃ coeffs : Fin m → ℝ,
                      (∀ k, 0 ≤ coeffs k) ∧ a₀ = ∑ k, coeffs k • a (indices k))
    ) := by
  intro hschema
  rcases range_closed_bounded with ⟨hclosed, hbounded⟩
  have hiff :=
      hschema (I := Set.Icc (0 : ℝ) 1) (n := 2)
        target
        row
        interior_nonempty hclosed hbounded
  have hcertificate :
      ∃ m : ℕ,
        ∃ indices : Fin m → Set.Icc (0 : ℝ) 1,
          ∃ coeffs : Fin m → ℝ,
            (∀ k, 0 ≤ coeffs k) ∧
              target =
                ∑ k, coeffs k • row (indices k) :=
    -- The specialized forward implication would still have to output a finite certificate.
    hiff.1 consequence
  -- The previously proved no-bound obstruction rules out every such finite certificate.
  exact no_finite_certificate hcertificate

/-- The parabola row range remains closed and bounded after adjoining a fixed
zero coordinate. -/
lemma lifted_range_closed_bounded :
    IsClosed (Set.range fun t => (row t, (0 : ℝ))) ∧
      Bornology.IsBounded
        (Set.range fun t => (row t, (0 : ℝ))) := by
  -- Transfer the already-proved closed/bounded range facts through the zero-lift
  -- equivalence used in the theorem statement.
  rcases range_closed_bounded with ⟨hclosed, hbounded⟩
  exact
    (isClosed_bounded_range_zeroLift_iff
      (a := row)).2 ⟨hclosed, hbounded⟩

/-- The zero-lifted parabola rows have closed bounded range, and the homogeneous
feasible set has nonempty interior. The target is valid and has no certificate
with at most two rows. -/
lemma lifted_consequence_without_certificate :
    (interior
      {x : Fin 2 → ℝ |
        ∀ t : Set.Icc (0 : ℝ) 1,
          dotProduct (row t) x ≤ 0}).Nonempty ∧
      IsClosed (Set.range fun t => (row t, (0 : ℝ))) ∧
        Bornology.IsBounded
          (Set.range fun t => (row t, (0 : ℝ))) ∧
          ((∀ ⦃x : Fin 2 → ℝ⦄,
              (∀ t : Set.Icc (0 : ℝ) 1,
                dotProduct (row t) x ≤ 0) →
                  dotProduct target x ≤ 0) ∧
            ¬ ∃ m : ℕ, m ≤ 2 ∧
              ∃ indices : Fin m → Set.Icc (0 : ℝ) 1,
                ∃ coeffs : Fin m → ℝ,
                  (∀ k, 0 ≤ coeffs k) ∧
                    target =
                      ∑ k, coeffs k • row (indices k)) := by
  rcases lifted_range_closed_bounded with
    ⟨hclosedLift, hboundedLift⟩
  refine
    ⟨interior_nonempty, hclosedLift, hboundedLift, ?_⟩
  -- Package the true forward consequence together with the already disproved finite
  -- certificate side, now using the textbook's original zero-lifted hypothesis.
  exact ⟨consequence,
    no_bounded_certificate⟩

/-- If validity of the parabola target were equivalent to a nonnegative certificate
with at most two rows, the lifted target would belong to the vertical cone. -/
lemma target_mem_coneK_of_certificate_iff
    (hiff :
      ((∀ ⦃x : Fin 2 → ℝ⦄,
          (∀ t : Set.Icc (0 : ℝ) 1,
            dotProduct (row t) x ≤ 0) →
              dotProduct target x ≤ 0) ↔
        ∃ m : ℕ, m ≤ 2 ∧
          ∃ indices : Fin m → Set.Icc (0 : ℝ) 1,
            ∃ coeffs : Fin m → ℝ,
              (∀ k, 0 ≤ coeffs k) ∧
                target =
                  ∑ k, coeffs k • row (indices k))) :
    (target, (0 : ℝ)) ∈
      coneK (n := 2)
        (Set.range fun t => (row t, (0 : ℝ))) := by
  have hcertificate :
      ∃ m : ℕ, m ≤ 2 ∧
        ∃ indices : Fin m → Set.Icc (0 : ℝ) 1,
          ∃ coeffs : Fin m → ℝ,
            (∀ k, 0 ≤ coeffs k) ∧
              target =
                ∑ k, coeffs k • row (indices k) :=
    -- The compact-curve family already satisfies the consequence side, so the specialized
    -- biconditional would have to output a finite nonnegative certificate.
    hiff.1 consequence
  rcases hcertificate with ⟨m, hm, indices, coeffs, hcoeffs, hsum⟩
  have hlam0 : 0 ≤ (0 : ℝ) := le_rfl
  have hEq :
      (target, (0 : ℝ)) =
        (0 : ℝ) • verticalVector 2 +
          ∑ k : Fin m, coeffs k •
            (row (indices k), (0 : ℝ)) := by
    apply Prod.ext
    · -- The first coordinate is exactly the finite row certificate furnished by `hiff`.
      simpa [Prod.fst_sum, verticalVector] using hsum
    · -- The scalar coordinate stays zero because every lifted row has zero scalar part.
      simp [Prod.snd_sum, verticalVector]
  -- The finite certificate gives cone membership with zero vertical coefficient.
  refine
    (mem_coneK_iff_exists_conicCombination
      (Sstar := Set.range fun t => (row t, (0 : ℝ)))
      (xStar := target) (muStar := (0 : ℝ))).2 ?_
  refine
    ⟨m, fun k => (row (indices k), (0 : ℝ)),
      0, coeffs, ?_, hlam0, hcoeffs, hEq⟩
  intro k
  exact ⟨indices k, rfl⟩

/-- Closedness and boundedness of the zero-lifted row range and nonempty feasible
interior do not suffice for the dimension-bounded homogeneous certificate
equivalence when the zero row is allowed. -/
lemma not_forall_of_closed_bounded_lift :
    ¬ (
      ∀ {I : Type} {n : ℕ} (a₀ : Fin n → ℝ) (a : I → (Fin n → ℝ)),
        (interior {x : Fin n → ℝ | ∀ i, dotProduct (a i) x ≤ 0}).Nonempty →
          IsClosed (Set.range fun i => (a i, (0 : ℝ))) →
            Bornology.IsBounded (Set.range fun i => (a i, (0 : ℝ))) →
              ((∀ ⦃x : Fin n → ℝ⦄,
                  (∀ i, dotProduct (a i) x ≤ 0) → dotProduct a₀ x ≤ 0) ↔
                ∃ m : ℕ, m ≤ n ∧
                  ∃ indices : Fin m → I,
                    ∃ coeffs : Fin m → ℝ,
                      (∀ k, 0 ≤ coeffs k) ∧ a₀ = ∑ k, coeffs k • a (indices k))
    ) := by
  intro hschema
  rcases lifted_range_closed_bounded with
    ⟨hclosedLift, hboundedLift⟩
  have hiff :
      ((∀ ⦃x : Fin 2 → ℝ⦄,
          (∀ t : Set.Icc (0 : ℝ) 1,
            dotProduct (row t) x ≤ 0) →
              dotProduct target x ≤ 0) ↔
        ∃ m : ℕ, m ≤ 2 ∧
          ∃ indices : Fin m → Set.Icc (0 : ℝ) 1,
            ∃ coeffs : Fin m → ℝ,
              (∀ k, 0 ≤ coeffs k) ∧
                target =
                  ∑ k, coeffs k • row (indices k)) :=
    hschema target
      row
      interior_nonempty
      hclosedLift hboundedLift
  -- Specializing the lifted-row theorem schema to the compact curve reproduces the
  -- already formalized false biconditional.
  exact not_certificate_iff hiff

end IndexedHomogeneousCounterexample

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Geometry.Convex.Cone.Hull
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Ring.Real
import ReasLib.Analysis.Convex.MinkowskiWeyl
import ReasLib.Analysis.Convex.MatrixPolyhedron.ActiveRows
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coefficient fibers of finitely generated cones

The coefficient fiber over a vector consists of all nonnegative coefficient vectors
whose combination of the given generators equals that vector. For a finite family of
nonzero generators spanning a salient cone, a linear functional strictly positive on
each generator gives coordinate bounds and hence compactness of the fiber.

For a point in the cone, the sum of the coefficients attains a maximum on its fiber.
Among the maximizers, choosing a coefficient vector with the fewest nonzero entries
gives a linearly independent family of supported generators.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 4.11.
-/


public section

open scoped BigOperators Matrix

namespace PointedCone

variable {n : ℕ}

/-- The nonnegative coefficient vectors representing `x` as a combination of `v`. -/
@[expose] def coefficientFiber
    {ι : Type*} [Fintype ι]
    (v : ι → Fin n → ℝ) (x : Fin n → ℝ) : Set (ι → ℝ) :=
  {c | (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i}

/-- If a finite family consists of nonzero vectors and generates a salient cone, a dot-product
functional is strictly positive on every generator. -/
lemma exists_pos_dotProduct_of_salient
    {ι : Type*} [Finite ι]
    (v : ι → Fin n → ℝ)
    (hv_ne : ∀ i, v i ≠ 0)
    (h_pointed :
      ((PointedCone.hull ℝ (Set.range v) : ConvexCone ℝ (Fin n → ℝ))).Salient) :
    ∃ d : Fin n → ℝ, ∀ i, 0 < d ⬝ᵥ v i := by
  classical
  let C : PointedCone ℝ (Fin n → ℝ) := PointedCone.hull ℝ (Set.range v)
  have hC_fg : C.FG := by
    -- The finite generating family makes the cone polyhedral.
    simpa [C] using Submodule.fg_span (Set.finite_range v)
  have hC_polyhedral : is_polyhedral_cone (C : Set (Fin n → ℝ)) :=
    (is_finitely_generated_cone_iff_is_polyhedral_cone (C := C)).mp hC_fg
  rcases (is_polyhedral_cone_iff.mp hC_polyhedral) with ⟨m, A, hC_eq⟩
  have hA_pointed : is_pointed ℝ (primal_feasible_region A 0) := by
    rw [is_pointed_iff_eq_zero_of_mem_linealitySpace]
    intro y hy
    have hzero : (0 : Fin n → ℝ) ∈ primal_feasible_region A 0 :=
      (mem_primal_feasible_region_iff A 0 0).2 (by simp)
    have hy_mem : y ∈ primal_feasible_region A 0 := by
      have := (mem_linealitySpace_iff.mp hy) hzero (1 : ℝ)
      simpa using this
    have hneg_mem : -y ∈ primal_feasible_region A 0 := by
      have := (mem_linealitySpace_iff.mp hy) hzero (-1 : ℝ)
      simpa using this
    have hyC : y ∈ (C : Set (Fin n → ℝ)) := by
      rw [hC_eq]
      exact hy_mem
    have hnegC : -y ∈ (C : Set (Fin n → ℝ)) := by
      rw [hC_eq]
      exact hneg_mem
    by_contra hy_ne
    exact h_pointed y hyC hy_ne hnegC
  refine ⟨-Matrix.rowSumFunctional A, ?_⟩
  intro i
  have hviC : v i ∈ (C : Set (Fin n → ℝ)) := by
    exact Submodule.subset_span ⟨i, rfl⟩
  have hviA : v i ∈ primal_feasible_region A 0 := by
    rw [hC_eq] at hviC
    exact hviC
  have hneg :=
    Matrix.rowSumFunctional_neg_of_mem_of_ne_zero
      A hA_pointed hviA (hv_ne i)
  -- Negating the row-sum functional turns strict negativity into strict positivity.
  simpa [dotProduct, Finset.sum_neg_distrib] using neg_pos.mpr hneg

/-- The coefficient fiber over nonzero generators of a salient cone is compact. -/
lemma isCompact_coefficientFiber
    {ι : Type*} [Fintype ι]
    (v : ι → Fin n → ℝ)
    (x : Fin n → ℝ)
    (hv_ne : ∀ i, v i ≠ 0)
    (h_pointed :
      ((PointedCone.hull ℝ (Set.range v) : ConvexCone ℝ (Fin n → ℝ))).Salient) :
    IsCompact (coefficientFiber v x) := by
  classical
  obtain ⟨d, hd⟩ :=
    exists_pos_dotProduct_of_salient v hv_ne h_pointed
  let B : ι → ℝ := fun i ↦ (d ⬝ᵥ x) / (d ⬝ᵥ v i)
  have hweighted (c : ι → ℝ) (hc : c ∈ coefficientFiber v x) :
      d ⬝ᵥ x = ∑ i, c i * (d ⬝ᵥ v i) := by
    rcases hc with ⟨hc_nonneg, hc_eq⟩
    rw [hc_eq]
    calc
      d ⬝ᵥ (∑ i, c i • v i) = ∑ t, ∑ i, d t * (c i * v i t) := by
        simp [dotProduct, Finset.mul_sum, Pi.smul_apply]
      _ = ∑ i, ∑ t, d t * (c i * v i t) := by
        rw [Finset.sum_comm]
      _ = ∑ i, c i * (d ⬝ᵥ v i) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [dotProduct, Finset.mul_sum, mul_left_comm, mul_comm]
  have hsubset : coefficientFiber v x ⊆ Set.Icc 0 B := by
    intro c hc
    rcases hc with ⟨hc_nonneg, hc_eq⟩
    constructor
    · exact hc_nonneg
    · intro i
      have hterm_nonneg : ∀ j : ι, 0 ≤ c j * (d ⬝ᵥ v j) := by
        intro j
        exact mul_nonneg (hc_nonneg j) (hd j).le
      have hi_le : c i * (d ⬝ᵥ v i) ≤ ∑ j, c j * (d ⬝ᵥ v j) := by
        exact Finset.single_le_sum (fun j _ ↦ hterm_nonneg j) (Finset.mem_univ i)
      rw [← hweighted c ⟨hc_nonneg, hc_eq⟩] at hi_le
      exact (le_div_iff₀ (hd i)).2 hi_le
  have hclosed : IsClosed (coefficientFiber v x) := by
    have hnonneg : IsClosed {c : ι → ℝ | ∀ i, 0 ≤ c i} := by
      change IsClosed (Set.Ici (0 : ι → ℝ))
      exact isClosed_Ici
    have hsum_continuous : Continuous (fun c : ι → ℝ ↦ ∑ i, c i • v i) := by
      fun_prop
    have heq : IsClosed {c : ι → ℝ | x = ∑ i, c i • v i} := by
      exact isClosed_eq continuous_const hsum_continuous
    simpa [coefficientFiber, Set.ofPred_and] using hnonneg.inter heq
  -- A closed subset of the compact coordinate box is compact.
  exact IsCompact.of_isClosed_subset isCompact_Icc hclosed hsubset

/-- Total coefficient mass attains a maximum on a nonempty coefficient fiber over nonzero
generators of a salient cone. -/
private lemma exists_maxMass_coefficient
    {ι : Type*} [Fintype ι]
    (v : ι → Fin n → ℝ)
    (x : Fin n → ℝ)
    (hv_ne : ∀ i, v i ≠ 0)
    (h_pointed :
      ((PointedCone.hull ℝ (Set.range v) : ConvexCone ℝ (Fin n → ℝ))).Salient)
    (hx : x ∈ (PointedCone.hull ℝ (Set.range v) : Set (Fin n → ℝ))) :
    ∃ c ∈ coefficientFiber v x,
      ∀ d ∈ coefficientFiber v x, ∑ i, d i ≤ ∑ i, c i := by
  obtain ⟨c₀, hc₀_nonneg, hc₀_eq⟩ :=
    PointedCone.mem_hull_range_iff_exists_nonneg_smul_sum.mp hx
  have hfiber_nonempty : (coefficientFiber v x).Nonempty :=
    ⟨c₀, hc₀_nonneg, hc₀_eq⟩
  have hcontinuous : Continuous (fun c : ι → ℝ ↦ ∑ i, c i) := by
    fun_prop
  -- Apply the extreme-value theorem to the compact coefficient fiber.
  exact
    (isCompact_coefficientFiber v x hv_ne h_pointed).exists_isMaxOn
      hfiber_nonempty hcontinuous.continuousOn

/-- The set of indices at which a finite real coefficient vector is nonzero. -/
@[expose] noncomputable def coefficientSupport
    {ι : Type*} [Fintype ι] (c : ι → ℝ) : Finset ι :=
  (Finsupp.equivFunOnFinite.symm c).support

/-- For nonzero generators of a salient cone and a point in their cone, there is a coefficient
vector maximizing total mass and minimizing support cardinality among the mass maximizers. -/
lemma exists_maxMass_minSupport
    {ι : Type*} [Fintype ι]
    (v : ι → Fin n → ℝ)
    (x : Fin n → ℝ)
    (hv_ne : ∀ i, v i ≠ 0)
    (h_pointed :
      ((PointedCone.hull ℝ (Set.range v) : ConvexCone ℝ (Fin n → ℝ))).Salient)
    (hx : x ∈ (PointedCone.hull ℝ (Set.range v) : Set (Fin n → ℝ))) :
    ∃ c ∈ coefficientFiber v x,
      (∀ d ∈ coefficientFiber v x, ∑ i, d i ≤ ∑ i, c i) ∧
        ∀ d ∈ coefficientFiber v x,
          (∑ i, d i = ∑ i, c i) →
            (coefficientSupport c).card ≤ (coefficientSupport d).card := by
  classical
  obtain ⟨cMax, hcMax, hcMaximal⟩ :=
    exists_maxMass_coefficient v x hv_ne h_pointed hx
  let P : ℕ → Prop := fun s ↦
    ∃ c ∈ coefficientFiber v x,
      (∀ d ∈ coefficientFiber v x, ∑ i, d i ≤ ∑ i, c i) ∧
        (coefficientSupport c).card = s
  have hP : ∃ s, P s := by
    exact ⟨(coefficientSupport cMax).card, cMax, hcMax, hcMaximal, rfl⟩
  rcases Nat.find_spec hP with ⟨c, hc, hcMaximal, hcCard⟩
  refine ⟨c, hc, hcMaximal, ?_⟩
  intro d hd hdMass
  have hdMaximal : ∀ e ∈ coefficientFiber v x, ∑ i, e i ≤ ∑ i, d i := by
    intro e he
    simpa [hdMass] using hcMaximal e he
  have hfind_le : Nat.find hP ≤ (coefficientSupport d).card := by
    exact Nat.find_min' hP ⟨d, hd, hdMaximal, rfl⟩
  simpa [hcCard] using hfind_le

/-- An index belongs to the coefficient support exactly when its coefficient is nonzero. -/
lemma mem_coefficientSupport_iff
    {ι : Type*} [Fintype ι]
    {c : ι → ℝ} {i : ι} :
    i ∈ coefficientSupport c ↔ c i ≠ 0 := by
  classical
  simp [coefficientSupport]

/-- A nontrivial relation with a positive coordinate gives a
nonnegative coefficient perturbation that removes at least one support index. -/
private lemma exists_supportReducing_perturbation
    {ι : Type*} [Fintype ι]
    (v : ι → Fin n → ℝ)
    (c : ι → ℝ)
    (hc_nonneg : ∀ i, 0 ≤ c i)
    (u : coefficientSupport c → ℝ)
    (hu_relation : ∑ i, u i • v i.1 = 0)
    (hu_pos : ∃ i, 0 < u i) :
    ∃ θ : ℝ, ∃ c' : ι → ℝ,
      0 < θ ∧
        (∀ i, 0 ≤ c' i) ∧
          (∑ i, c' i • v i) = ∑ i, c i • v i ∧
            (∑ i, c' i) =
              (∑ i, c i) - θ * ∑ i : coefficientSupport c, u i ∧
              (coefficientSupport c').card < (coefficientSupport c).card := by
  classical
  let S := coefficientSupport c
  let positive : Finset S := Finset.univ.filter (fun i ↦ 0 < u i)
  obtain ⟨i₀, hi₀, hmin⟩ :
      ∃ i₀ ∈ positive, ∀ j ∈ positive, c i₀.1 / u i₀ ≤ c j.1 / u j := by
    -- Choose the largest admissible step by minimizing the positive-coordinate ratios.
    apply positive.exists_min_image fun i ↦ c i.1 / u i
    obtain ⟨i, hi⟩ := hu_pos
    have hi_positive : i ∈ positive := by simp [positive, hi]
    exact ⟨i, hi_positive⟩
  have hui₀_pos : 0 < u i₀ := by
    simpa [positive] using hi₀
  have hci₀_pos : 0 < c i₀.1 := by
    have hne : c i₀.1 ≠ 0 := mem_coefficientSupport_iff.mp i₀.2
    exact lt_of_le_of_ne (hc_nonneg i₀.1) hne.symm
  let θ : ℝ := c i₀.1 / u i₀
  have hθ_pos : 0 < θ := div_pos hci₀_pos hui₀_pos
  let uFull : ι → ℝ := fun i ↦ if hi : i ∈ S then u ⟨i, hi⟩ else 0
  let c' : ι → ℝ := fun i ↦ c i - θ * uFull i
  have huFull_relation : ∑ i : ι, uFull i • v i = 0 := by
    calc
      ∑ i : ι, uFull i • v i =
          ∑ i ∈ S, uFull i • v i := by
            symm
            refine Finset.sum_subset (Finset.subset_univ S) ?_
            intro i hi hnot
            have hiS : i ∉ S := by simpa using hnot
            simp [uFull, hiS]
      _ = ∑ i : S, u i • v i.1 := by
            calc
              ∑ i ∈ S, uFull i • v i = ∑ i : S, uFull i.1 • v i.1 :=
                Finset.sum_subtype S (fun _ ↦ Iff.rfl) _
              _ = ∑ i : S, u i • v i.1 := by
                apply Fintype.sum_congr
                intro i
                simp [uFull, i.2]
      _ = 0 := hu_relation
  have huFull_sum : ∑ i : ι, uFull i = ∑ i : S, u i := by
    calc
      ∑ i : ι, uFull i = ∑ i ∈ S, uFull i := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) ?_
        intro i hi hnot
        have hiS : i ∉ S := by simpa using hnot
        simp [uFull, hiS]
      _ = ∑ i : S, u i := by
        calc
          ∑ i ∈ S, uFull i = ∑ i : S, uFull i.1 :=
            Finset.sum_subtype S (fun _ ↦ Iff.rfl) _
          _ = ∑ i : S, u i := by
            apply Fintype.sum_congr
            intro i
            simp [uFull, i.2]
  have hc'_nonneg : ∀ i, 0 ≤ c' i := by
    intro i
    by_cases hiS : i ∈ S
    · let is : S := ⟨i, hiS⟩
      by_cases hui_pos : 0 < u is
      · have hi_positive : is ∈ positive := by simp [positive, hui_pos]
        have hratio : θ ≤ c i / u is := by
          simpa [θ, is] using hmin is hi_positive
        have hmul : θ * u is ≤ c i := (le_div_iff₀ hui_pos).mp hratio
        simpa [c', uFull, hiS, is] using sub_nonneg.mpr hmul
      · have hui_nonpos : u is ≤ 0 := le_of_not_gt hui_pos
        have hmul_nonpos : θ * u is ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hθ_pos.le hui_nonpos
        have : θ * u is ≤ c i := le_trans hmul_nonpos (hc_nonneg i)
        simpa [c', uFull, hiS, is] using sub_nonneg.mpr this
    · have hci : c i = 0 := by
        exact not_ne_iff.mp (mt mem_coefficientSupport_iff.mpr hiS)
      simp [c', uFull, hiS, hci]
  have hc'_sum_v : (∑ i, c' i • v i) = ∑ i, c i • v i := by
    calc
      ∑ i, c' i • v i =
          (∑ i, c i • v i) - θ • ∑ i, uFull i • v i := by
            simp [c', sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
      _ = ∑ i, c i • v i := by rw [huFull_relation]; simp
  have hc'_mass :
      (∑ i, c' i) = (∑ i, c i) - θ * ∑ i : S, u i := by
    calc
      ∑ i, c' i = (∑ i, c i) - ∑ i, θ * uFull i := by
        simp [c', Finset.sum_sub_distrib]
      _ = (∑ i, c i) - θ * ∑ i, uFull i := by
        rw [Finset.mul_sum]
      _ = (∑ i, c i) - θ * ∑ i : S, u i := by
        rw [huFull_sum]
  have hc'i₀ : c' i₀.1 = 0 := by
    have hθ_mul : θ * u i₀ = c i₀.1 := by
      dsimp [θ]
      field_simp [hui₀_pos.ne']
    simp [c', uFull, i₀.2, hθ_mul]
  have hsupport_subset : coefficientSupport c' ⊆ S.erase i₀.1 := by
    intro i hi
    rw [Finset.mem_erase]
    constructor
    · intro hieq
      subst i
      exact (mem_coefficientSupport_iff.mp hi) hc'i₀
    · by_contra hiS
      have hci : c i = 0 := by
        exact not_ne_iff.mp (mt mem_coefficientSupport_iff.mpr hiS)
      have hc'i : c' i = 0 := by simp [c', uFull, hiS, hci]
      exact (mem_coefficientSupport_iff.mp hi) hc'i
  have hsupport_card :
      (coefficientSupport c').card < (coefficientSupport c).card := by
    calc
      (coefficientSupport c').card ≤ (S.erase i₀.1).card :=
        Finset.card_le_card hsupport_subset
      _ < S.card := Finset.card_erase_lt_of_mem i₀.2
      _ = (coefficientSupport c).card := rfl
  exact ⟨θ, c', hθ_pos, hc'_nonneg, hc'_sum_v, hc'_mass, hsupport_card⟩

/-- A nonzero relation of nonpositive total mass on the support of a
mass maximizer has a positive coordinate. -/
private lemma exists_pos_relation_coordinate_of_maxMass
    {ι : Type*} [Fintype ι]
    (v : ι → Fin n → ℝ)
    (x : Fin n → ℝ)
    (c : ι → ℝ)
    (hc : c ∈ coefficientFiber v x)
    (hc_max : ∀ d ∈ coefficientFiber v x, ∑ i, d i ≤ ∑ i, c i)
    (u : coefficientSupport c → ℝ)
    (hu_relation : ∑ i, u i • v i.1 = 0)
    (hu_ne : ∃ i, u i ≠ 0)
    (hu_sum_nonpos : ∑ i, u i ≤ 0) :
    ∃ i, 0 < u i := by
  classical
  by_contra hu_not_pos
  have hu_nonpos : ∀ i, u i ≤ 0 := by
    intro i
    exact le_of_not_gt (fun hi ↦ hu_not_pos ⟨i, hi⟩)
  have hu_sum_ne : (∑ i, u i) ≠ 0 := by
    intro hu_zero
    obtain ⟨i, hi⟩ := hu_ne
    have hall_zero :=
      (Finset.sum_eq_zero_iff_of_nonpos (fun j _ ↦ hu_nonpos j)).mp hu_zero
    exact hi (hall_zero i (Finset.mem_univ i))
  have hu_sum_neg : ∑ i, u i < 0 := lt_of_le_of_ne hu_sum_nonpos hu_sum_ne
  let S := coefficientSupport c
  let uFull : ι → ℝ := fun i ↦ if hi : i ∈ S then u ⟨i, hi⟩ else 0
  let c' : ι → ℝ := fun i ↦ c i - uFull i
  have huFull_relation : ∑ i : ι, uFull i • v i = 0 := by
    calc
      ∑ i : ι, uFull i • v i = ∑ i ∈ S, uFull i • v i := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) ?_
        intro i hi hnot
        have hiS : i ∉ S := by simpa using hnot
        simp [uFull, hiS]
      _ = ∑ i : S, u i • v i.1 := by
        calc
          ∑ i ∈ S, uFull i • v i = ∑ i : S, uFull i.1 • v i.1 :=
            Finset.sum_subtype S (fun _ ↦ Iff.rfl) _
          _ = ∑ i : S, u i • v i.1 := by
            apply Fintype.sum_congr
            intro i
            simp [uFull, i.2]
      _ = 0 := hu_relation
  have huFull_sum : ∑ i : ι, uFull i = ∑ i : S, u i := by
    calc
      ∑ i : ι, uFull i = ∑ i ∈ S, uFull i := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) ?_
        intro i hi hnot
        have hiS : i ∉ S := by simpa using hnot
        simp [uFull, hiS]
      _ = ∑ i : S, u i := by
        calc
          ∑ i ∈ S, uFull i = ∑ i : S, uFull i.1 :=
            Finset.sum_subtype S (fun _ ↦ Iff.rfl) _
          _ = ∑ i : S, u i := by
            apply Fintype.sum_congr
            intro i
            simp [uFull, i.2]
  have hc'_nonneg : ∀ i, 0 ≤ c' i := by
    intro i
    by_cases hiS : i ∈ S
    · have hui : u ⟨i, hiS⟩ ≤ 0 := hu_nonpos ⟨i, hiS⟩
      have : uFull i ≤ c i := by
        simpa [uFull, hiS] using le_trans hui (hc.1 i)
      exact sub_nonneg.mpr this
    · have hci : c i = 0 := by
        exact not_ne_iff.mp (mt mem_coefficientSupport_iff.mpr hiS)
      simp [c', uFull, hiS, hci]
  have hc'_sum_v : (∑ i, c' i • v i) = ∑ i, c i • v i := by
    calc
      ∑ i, c' i • v i = (∑ i, c i • v i) - ∑ i, uFull i • v i := by
        simp [c', sub_smul, Finset.sum_sub_distrib]
      _ = ∑ i, c i • v i := by rw [huFull_relation]; simp
  have hc'_fiber : c' ∈ coefficientFiber v x := by
    refine ⟨hc'_nonneg, ?_⟩
    exact hc.2.trans hc'_sum_v.symm
  have hc'_mass : (∑ i, c' i) = (∑ i, c i) - ∑ i : S, u i := by
    calc
      ∑ i, c' i = (∑ i, c i) - ∑ i, uFull i := by
        simp [c', Finset.sum_sub_distrib]
      _ = (∑ i, c i) - ∑ i : S, u i := by rw [huFull_sum]
  have hmax_bound := hc_max c' hc'_fiber
  rw [hc'_mass] at hmax_bound
  linarith

/-- A nonzero support relation of nonpositive total contradicts either
mass maximality or support minimality. -/
private lemma false_of_nonpos_relation_of_maxMass_minSupport
    {ι : Type*} [Fintype ι]
    (v : ι → Fin n → ℝ)
    (x : Fin n → ℝ)
    (c : ι → ℝ)
    (hc : c ∈ coefficientFiber v x)
    (hc_max : ∀ d ∈ coefficientFiber v x, ∑ i, d i ≤ ∑ i, c i)
    (hc_min :
      ∀ d ∈ coefficientFiber v x,
        (∑ i, d i = ∑ i, c i) →
          (coefficientSupport c).card ≤ (coefficientSupport d).card)
    (u : coefficientSupport c → ℝ)
    (hu_relation : ∑ i, u i • v i.1 = 0)
    (hu_ne : ∃ i, u i ≠ 0)
    (hu_sum_nonpos : ∑ i, u i ≤ 0) :
    False := by
  obtain ⟨i, hui_pos⟩ :=
    exists_pos_relation_coordinate_of_maxMass
      v x c hc hc_max u hu_relation hu_ne hu_sum_nonpos
  obtain ⟨θ, c', hθ_pos, hc'_nonneg, hc'_sum_v, hc'_mass, hc'_support⟩ :=
    exists_supportReducing_perturbation v c hc.1 u hu_relation ⟨i, hui_pos⟩
  have hc'_fiber : c' ∈ coefficientFiber v x := by
    refine ⟨hc'_nonneg, ?_⟩
    exact hc.2.trans hc'_sum_v.symm
  rcases lt_or_eq_of_le hu_sum_nonpos with hu_sum_neg | hu_sum_zero
  · have hmax_bound := hc_max c' hc'_fiber
    rw [hc'_mass] at hmax_bound
    nlinarith
  · have hc'_same_mass : ∑ i, c' i = ∑ i, c i := by
      rw [hc'_mass, hu_sum_zero]
      ring
    have hminimal := hc_min c' hc'_fiber hc'_same_mass
    exact (not_lt_of_ge hminimal) hc'_support

/-- A mass-maximal, support-minimal coefficient representation has
linearly independent support. -/
lemma linearIndependent_support_of_maxMass_minSupport
    {ι : Type*} [Fintype ι]
    (v : ι → Fin n → ℝ)
    (x : Fin n → ℝ)
    (c : ι → ℝ)
    (hc : c ∈ coefficientFiber v x)
    (hc_max : ∀ d ∈ coefficientFiber v x, ∑ i, d i ≤ ∑ i, c i)
    (hc_min :
      ∀ d ∈ coefficientFiber v x,
        (∑ i, d i = ∑ i, c i) →
          (coefficientSupport c).card ≤ (coefficientSupport d).card) :
    LinearIndependent ℝ (fun i : coefficientSupport c ↦ v i.1) := by
  classical
  by_contra hdependent
  obtain ⟨u₀, hu₀_relation, i₀, hu₀_ne⟩ :=
    (Fintype.not_linearIndependent_iff).mp hdependent
  by_cases hsum : ∑ i, u₀ i ≤ 0
  · exact
      false_of_nonpos_relation_of_maxMass_minSupport
        v x c hc hc_max hc_min u₀ hu₀_relation ⟨i₀, hu₀_ne⟩ hsum
  · let u : coefficientSupport c → ℝ := fun i ↦ -u₀ i
    have hu_relation : ∑ i, u i • v i.1 = 0 := by
      have hneg := congrArg Neg.neg hu₀_relation
      simpa [u, neg_smul, Finset.sum_neg_distrib] using hneg
    have hu_ne : ∃ i, u i ≠ 0 := by
      have hi₀ : u i₀ ≠ 0 := by simpa [u] using hu₀_ne
      exact ⟨i₀, hi₀⟩
    have hu_sum_nonpos : ∑ i, u i ≤ 0 := by
      have hsum_pos : 0 < ∑ i, u₀ i := lt_of_not_ge hsum
      calc
        ∑ i, u i = -(∑ i, u₀ i) := by simp [u]
        _ ≤ 0 := neg_nonpos.mpr hsum_pos.le
    exact
      false_of_nonpos_relation_of_maxMass_minSupport
        v x c hc hc_max hc_min u hu_relation hu_ne hu_sum_nonpos

end PointedCone

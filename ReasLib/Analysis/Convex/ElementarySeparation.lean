/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.ElementaryVector
public import ReasLib.Analysis.Convex.IntervalBoxSeparation
import ReasLib.Analysis.Convex.Helly
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Elementary separation of interval boxes

Given a subspace of a finite-dimensional real coordinate space and a box of
nonempty real intervals, exactly one of two alternatives holds. The box meets
the subspace, or a vector in the orthogonal complement has strictly positive
dot product throughout the box. In the latter case the separating vector
can be chosen elementary, with minimal support among nonzero vectors in the
orthogonal complement.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 22.
-/

public section

/-- A vector lies in `L` if its dot product with every elementary vector of the
orthogonal complement of `L` vanishes. -/
lemma Submodule.mem_of_dotProduct_eq_zero_on_elementary_orthogonal
    {N : ℕ} (L : Submodule ℝ (Fin N → ℝ)) (x : Fin N → ℝ)
    (hx :
      ∀ y : Fin N → ℝ,
        Submodule.IsElementaryVector (orthogonalComplement N L) y →
          dotProduct y x = 0) :
    x ∈ L := by
  have hSpanZero :
      ∀ y : Fin N → ℝ,
        y ∈ Submodule.span ℝ
          {w : Fin N → ℝ | Submodule.IsElementaryVector (orthogonalComplement N L) w} →
          dotProduct y x = 0 := by
    intro y hy
    refine Submodule.span_induction
      (p := fun y _ => dotProduct y x = 0) ?_ ?_ ?_ ?_ hy
    · intro w hw
      exact hx w hw
    · simp [dotProduct]
    · intro u v hu hv
      intro hu0 hv0
      simpa [add_dotProduct, hu0, hv0]
    · intro a w hw
      intro hw0
      simp [smul_dotProduct, hw0, smul_eq_mul]
  rw [← orthogonalComplement_orthogonalComplement L]
  intro y hy
  exact (dotProduct_comm x y).trans
    (hSpanZero y ((orthogonalComplement N L).mem_span_elementaryVectors hy))

/-- The number of coordinates whose sets are neither subsingletons nor the entire real line. -/
private noncomputable def nontrivialCoordCount {N : ℕ}
    (I : Fin N → Set ℝ) : ℕ :=
  (@Finset.filter (Fin N)
      (fun j => ¬ Set.Subsingleton (I j) ∧ I j ≠ Set.univ)
      (Classical.decPred _) Finset.univ).card

/-- If the nontrivial coordinate count vanishes, each coordinate set is a subsingleton
or the entire real line. -/
private lemma subsingleton_or_univ_of_count_eq_zero
    {N : ℕ} (I : Fin N → Set ℝ)
    (hCount : nontrivialCoordCount I = 0)
    (j : Fin N) :
    Set.Subsingleton (I j) ∨ I j = Set.univ := by
  classical
  by_contra hTrivial
  have hNotSub : ¬ Set.Subsingleton (I j) := by
    intro hSub
    exact hTrivial (Or.inl hSub)
  have hNotUniv : I j ≠ Set.univ := by
    intro hUniv
    exact hTrivial (Or.inr hUniv)
  have hj :
      j ∈ (Finset.univ.filter fun k =>
        ¬ Set.Subsingleton (I k) ∧ I k ≠ Set.univ) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact ⟨hNotSub, hNotUniv⟩
  have hPos :
      0 < nontrivialCoordCount I := by
    simpa [nontrivialCoordCount] using
      Finset.card_pos.mpr ⟨j, hj⟩
  linarith

/-- A positive count yields a coordinate whose set is neither a subsingleton nor the whole line. -/
private lemma exists_nontrivial_coord_of_count_pos
    {N : ℕ} (I : Fin N → Set ℝ)
    (hPos : 0 < nontrivialCoordCount I) :
    ∃ j : Fin N, ¬ Set.Subsingleton (I j) ∧ I j ≠ Set.univ := by
  classical
  have hCardPos :
      0 < (Finset.univ.filter fun j =>
        ¬ Set.Subsingleton (I j) ∧ I j ≠ Set.univ).card := by
    simpa [nontrivialCoordCount] using hPos
  rcases Finset.card_pos.mp hCardPos with ⟨j, hj⟩
  exact ⟨j, (Finset.mem_filter.mp hj).2⟩

/-- Replacing a counted coordinate set with the whole line strictly decreases the count. -/
private lemma nontrivialCoordCount_update_univ_lt
    {N : ℕ} (I : Fin N → Set ℝ) {j : Fin N}
    (hj : ¬ Set.Subsingleton (I j) ∧ I j ≠ Set.univ) :
    nontrivialCoordCount (Function.update I j Set.univ) <
      nontrivialCoordCount I := by
  classical
  let s : Finset (Fin N) :=
    Finset.univ.filter fun k => ¬ Set.Subsingleton (I k) ∧ I k ≠ Set.univ
  let s' : Finset (Fin N) :=
    Finset.univ.filter fun k =>
      ¬ Set.Subsingleton (Function.update I j Set.univ k) ∧
        Function.update I j Set.univ k ≠ Set.univ
  have hs'subset : s' ⊆ s := by
    intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    by_cases hkj : k = j
    · have : Function.update I j Set.univ k = Set.univ := by
        simp [Function.update, hkj]
      exact False.elim (hk'.2 this)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Function.update, hkj] using hk'⟩
  have hjmem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  have hjnotmem : j ∉ s' := by
    intro hj'
    have hj'' := (Finset.mem_filter.mp hj').2
    have : Function.update I j Set.univ j = Set.univ := by simp
    exact hj''.2 this
  have hcardLe : s'.card ≤ s.card := Finset.card_le_card hs'subset
  have hcardNe : s'.card ≠ s.card := by
    intro hEqCard
    have hsEq : s' = s := Finset.eq_of_subset_of_card_le hs'subset (by simpa [hEqCard])
    exact hjnotmem (hsEq ▸ hjmem)
  simpa [nontrivialCoordCount, s, s'] using
    Nat.lt_of_le_of_ne hcardLe hcardNe

/-- Replacing a counted coordinate set with a singleton strictly decreases the count. -/
private lemma nontrivialCoordCount_update_singleton_lt
    {N : ℕ} (I : Fin N → Set ℝ) {j : Fin N} {α : ℝ}
    (hj : ¬ Set.Subsingleton (I j) ∧ I j ≠ Set.univ) :
    nontrivialCoordCount (Function.update I j ({α} : Set ℝ)) <
      nontrivialCoordCount I := by
  classical
  let s : Finset (Fin N) :=
    Finset.univ.filter fun k => ¬ Set.Subsingleton (I k) ∧ I k ≠ Set.univ
  let s' : Finset (Fin N) :=
    Finset.univ.filter fun k =>
      ¬ Set.Subsingleton (Function.update I j ({α} : Set ℝ) k) ∧
        Function.update I j ({α} : Set ℝ) k ≠ Set.univ
  have hs'subset : s' ⊆ s := by
    intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    by_cases hkj : k = j
    · have : Set.Subsingleton ({α} : Set ℝ) := Set.subsingleton_singleton
      have hUpdateSub :
          Set.Subsingleton (Function.update I j ({α} : Set ℝ) k) := by
        simpa [Function.update, hkj] using this
      exact False.elim (hk'.1 hUpdateSub)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Function.update, hkj] using hk'⟩
  have hjmem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  have hjnotmem : j ∉ s' := by
    intro hj'
    have hj'' := (Finset.mem_filter.mp hj').2
    have hUpdateSub :
        Set.Subsingleton (Function.update I j ({α} : Set ℝ) j) := by
      simpa using (Set.subsingleton_singleton : Set.Subsingleton ({α} : Set ℝ))
    exact hj''.1 hUpdateSub
  have hcardLe : s'.card ≤ s.card := Finset.card_le_card hs'subset
  have hcardNe : s'.card ≠ s.card := by
    intro hEqCard
    have hsEq : s' = s := Finset.eq_of_subset_of_card_le hs'subset (by simpa [hEqCard])
    exact hjnotmem (hsEq ▸ hjmem)
  simpa [nontrivialCoordCount, s, s'] using
    Nat.lt_of_le_of_ne hcardLe hcardNe

/-- If the dot products with `zStar` and with `-zStar` both fail to be strictly positive
throughout a box of nonempty real intervals, the box contains a point with zero dot product
with `zStar`. -/
lemma Set.exists_mem_pi_dotProduct_eq_zero_of_not_pos
    {N : ℕ} (I : Fin N → Set ℝ)
    (hI_interval : ∀ j, Set.OrdConnected (I j))
    (hI_nonempty : ∀ j, (I j).Nonempty)
    {zStar : Fin N → ℝ}
    (hNotPos : ¬ (∀ z : Fin N → ℝ, (∀ j, z j ∈ I j) → 0 < dotProduct zStar z))
    (hNotNegPos : ¬ (∀ z : Fin N → ℝ, (∀ j, z j ∈ I j) → 0 < dotProduct (-zStar) z)) :
    ∃ z : Fin N → ℝ, (∀ j, z j ∈ I j) ∧ dotProduct zStar z = 0 := by
  have hBoxConvex : Convex ℝ (Set.univ.pi I) :=
    convex_pi fun {j} _ ↦ (hI_interval j).convex
  have hNotPos' :
      ∃ z : Fin N → ℝ, (∀ j, z j ∈ I j) ∧ dotProduct zStar z ≤ 0 := by
    simpa [not_lt] using hNotPos
  have hNotNegPos' :
      ∃ z : Fin N → ℝ, (∀ j, z j ∈ I j) ∧ 0 ≤ dotProduct zStar z := by
    simpa [neg_dotProduct, not_lt] using hNotNegPos
  rcases hNotPos' with ⟨z0, hz0I, hz0Nonpos⟩
  rcases hNotNegPos' with ⟨z1, hz1I, hz1Nonneg⟩
  by_cases hz0Zero : dotProduct zStar z0 = 0
  · exact ⟨z0, hz0I, hz0Zero⟩
  by_cases hz1Zero : dotProduct zStar z1 = 0
  · exact ⟨z1, hz1I, hz1Zero⟩
  have hz0Neg : dotProduct zStar z0 < 0 := lt_of_le_of_ne hz0Nonpos hz0Zero
  have hz1Pos : 0 < dotProduct zStar z1 := lt_of_le_of_ne hz1Nonneg (Ne.symm hz1Zero)
  let t : ℝ := dotProduct zStar z1 / (dotProduct zStar z1 - dotProduct zStar z0)
  have hDenPos : 0 < dotProduct zStar z1 - dotProduct zStar z0 := by
    linarith
  have htNonneg : 0 ≤ t := by
    exact le_of_lt (div_pos hz1Pos hDenPos)
  have htLe : t ≤ 1 := by
    have hDenNe : dotProduct zStar z1 - dotProduct zStar z0 ≠ 0 := by linarith
    rw [show (1 : ℝ) = (dotProduct zStar z1 - dotProduct zStar z0) /
        (dotProduct zStar z1 - dotProduct zStar z0) by
          field_simp [hDenNe]]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hDenPos)
  let z : Fin N → ℝ := t • z0 + (1 - t) • z1
  have hzI : ∀ j, z j ∈ I j := by
    have htOneNonneg : 0 ≤ 1 - t := sub_nonneg.mpr htLe
    have htSum : t + (1 - t) = 1 := by ring
    exact Set.mem_univ_pi.mp (hBoxConvex (Set.mem_univ_pi.mpr hz0I)
      (Set.mem_univ_pi.mpr hz1I) htNonneg htOneNonneg htSum)
  have hzDotZero : dotProduct zStar z = 0 := by
    have hDenNe : dotProduct zStar z1 - dotProduct zStar z0 ≠ 0 := by linarith
    calc
      dotProduct zStar z
          = t * dotProduct zStar z0 + (1 - t) * dotProduct zStar z1 := by
              simp [z, dotProduct_add, dotProduct_smul, smul_eq_mul, mul_comm, mul_left_comm,
                mul_assoc]
      _ = t * dotProduct zStar z0 - t * dotProduct zStar z1 + dotProduct zStar z1 := by
            ring
      _ = 0 := by
            have htMul :
                t * (dotProduct zStar z1 - dotProduct zStar z0) = dotProduct zStar z1 := by
              dsimp [t]
              field_simp [hDenNe]
            nlinarith
  exact ⟨z, hzI, hzDotZero⟩

/-- The set of possible values of coordinate `j` for vectors with zero dot product with
`zStar` that satisfy the constraints `I k` at every coordinate `k ≠ j`. -/
@[expose] def Set.intervalBoxZeroProjection
    {N : ℕ} (I : Fin N → Set ℝ) (j : Fin N) (zStar : Fin N → ℝ) : Set ℝ :=
  {α : ℝ |
    ∃ z : Fin N → ℝ,
      z j = α ∧
        (∀ k, k ≠ j → z k ∈ I k) ∧
        dotProduct zStar z = 0}

/-- The zero dot product constraint with `zStar`, together with the interval constraints at
all coordinates other than `j`, has order-connected image on coordinate `j`. -/
lemma Set.ordConnected_intervalBoxZeroProjection
    {N : ℕ} (I : Fin N → Set ℝ) (j : Fin N) (zStar : Fin N → ℝ)
    (hI_interval : ∀ k, Set.OrdConnected (I k)) :
    Set.OrdConnected
      (Set.intervalBoxZeroProjection I j zStar) := by
  have hConvex :
      Convex ℝ (Set.intervalBoxZeroProjection I j zStar) := by
    intro α0 hα0 α1 hα1 a b ha hb hab
    rcases hα0 with ⟨x0, hx0j, hx0I, hx0Zero⟩
    rcases hα1 with ⟨x1, hx1j, hx1I, hx1Zero⟩
    refine ⟨a • x0 + b • x1, ?_, ?_, ?_⟩
    · simp [hx0j, hx1j, smul_eq_mul, left_distrib, right_distrib, sub_eq_add_neg, add_comm,
        add_left_comm, add_assoc, mul_comm, mul_left_comm, mul_assoc]
    · intro k hk
      exact (hI_interval k).convex (hx0I k hk) (hx1I k hk) ha hb hab
    · simp [dotProduct_add, dotProduct_smul, hx0Zero, hx1Zero, smul_eq_mul]
  exact hConvex.ordConnected

/-- A box of nonempty intervals that are singletons or whole lines meets `L` if no elementary
vector of its orthogonal complement has strictly positive dot product throughout the box. -/
private lemma exists_mem_pi_of_no_elementary_separator_base
    {N : ℕ} (L : Submodule ℝ (Fin N → ℝ)) (I : Fin N → Set ℝ)
    (hI_interval : ∀ j, Set.OrdConnected (I j))
    (hI_nonempty : ∀ j, (I j).Nonempty)
    (hCount : nontrivialCoordCount I = 0)
    (hNoElemSep :
      ∀ zStar : Fin N → ℝ,
        zStar ∈ orthogonalComplement N L →
        Submodule.IsElementaryVector (orthogonalComplement N L) zStar →
        ¬ (∀ z : Fin N → ℝ, (∀ j, z j ∈ I j) → 0 < dotProduct zStar z)) :
    ∃ z : Fin N → ℝ, z ∈ L ∧ ∀ j, z j ∈ I j := by
  classical
  let a : Fin N → ℝ := fun j => Classical.choose (hI_nonempty j)
  let U : Submodule ℝ (Fin N → ℝ) :=
    { carrier := {u : Fin N → ℝ | ∀ j, I j ≠ Set.univ → u j = 0}
      zero_mem' := by
        intro j hj
        simp
      add_mem' := by
        intro u v hu hv j hj
        simp [hu j hj, hv j hj]
      smul_mem' := by
        intro c u hu j hj
        simp [hu j hj] }
  let L0 : Submodule ℝ (Fin N → ℝ) := L + U
  have hLiftElementary :
      ∀ y : Fin N → ℝ,
        Submodule.IsElementaryVector (orthogonalComplement N L0) y →
          Submodule.IsElementaryVector (orthogonalComplement N L) y := by
    intro y hyElem
    have hyOrthL0 : y ∈ orthogonalComplement N L0 := hyElem.2.1
    have hyOrthL : y ∈ orthogonalComplement N L := by
      exact fun z hz ↦ hyOrthL0 z (Submodule.mem_sup.mpr ⟨z, hz, 0, U.zero_mem, by simp⟩)
    have hyFreeZero : ∀ j : Fin N, I j = Set.univ → y j = 0 := by
      intro j hjUniv
      let ej : Fin N → ℝ := fun k => if k = j then 1 else 0
      have hejU : ej ∈ U := by
        intro k hk
        by_cases hkj : k = j
        · subst hkj
          exact False.elim (hk hjUniv)
        · simp [ej, hkj]
      have hejL0 : ej ∈ L0 := by
        exact Submodule.mem_sup.mpr ⟨0, L.zero_mem, ej, hejU, by simp⟩
      have hdot : dotProduct ej y = 0 := (dotProduct_comm ej y).trans (hyOrthL0 ej hejL0)
      simpa [ej, dotProduct] using hdot
    refine ⟨hyElem.1, hyOrthL, ?_⟩
    intro hSmall
    rcases hSmall with ⟨w, hwNe, hwOrthL, hwSupport⟩
    have hwFreeZero : ∀ j : Fin N, I j = Set.univ → w j = 0 := by
      intro j hjUniv
      by_contra hwjNe
      have hwj : j ∈ Function.support w := by
        simpa [Function.support] using hwjNe
      have hyj : j ∈ Function.support y := hwSupport.1 hwj
      have hyjNe : y j ≠ 0 := by
        simpa [Function.support] using hyj
      exact hyjNe (hyFreeZero j hjUniv)
    have hwOrthL0 : w ∈ orthogonalComplement N L0 := by
      intro z hz
      rcases Submodule.mem_sup.mp hz with ⟨l, hlL, u, huU, hzEq⟩
      have hdotL : dotProduct l w = 0 := (dotProduct_comm l w).trans (hwOrthL l hlL)
      have hdotU : dotProduct u w = 0 := by
        rw [dotProduct]
        refine Finset.sum_eq_zero ?_
        intro k hk
        by_cases hkUniv : I k = Set.univ
        · have hwk : w k = 0 := hwFreeZero k hkUniv
          simp [hwk]
        · have huk : u k = 0 := huU k hkUniv
          simp [huk]
      have hdotLU : dotProduct (l + u) w = 0 := by
        simp [add_dotProduct, hdotL, hdotU]
      simpa only [hzEq, dotProduct_comm w z] using hdotLU
    exact hyElem.2.2 ⟨w, hwNe, hwOrthL0, hwSupport⟩
  have haL0 : a ∈ L0 := by
    apply Submodule.mem_of_dotProduct_eq_zero_on_elementary_orthogonal (L := L0)
    intro y hyElem
    have hyElemL : Submodule.IsElementaryVector (orthogonalComplement N L) y :=
      hLiftElementary y hyElem
    have hyOrthL : y ∈ orthogonalComplement N L := hyElemL.2.1
    have hNotPos : ¬ (∀ z : Fin N → ℝ, (∀ j, z j ∈ I j) → 0 < dotProduct y z) :=
      hNoElemSep y hyOrthL hyElemL
    have hNotNegPos : ¬ (∀ z : Fin N → ℝ, (∀ j, z j ∈ I j) → 0 < dotProduct (-y) z) := by
      exact hNoElemSep (-y) ((orthogonalComplement N L).neg_mem hyOrthL)
        (Submodule.IsElementaryVector.neg hyElemL)
    rcases Set.exists_mem_pi_dotProduct_eq_zero_of_not_pos
        (I := I) hI_interval hI_nonempty hNotPos hNotNegPos with
      ⟨z, hzI, hzZero⟩
    have hyFreeZero : ∀ j : Fin N, I j = Set.univ → y j = 0 := by
      intro j hjUniv
      have hyOrthL0 : y ∈ orthogonalComplement N L0 := hyElem.2.1
      let ej : Fin N → ℝ := fun k => if k = j then 1 else 0
      have hejU : ej ∈ U := by
        intro k hk
        by_cases hkj : k = j
        · subst hkj
          exact False.elim (hk hjUniv)
        · simp [ej, hkj]
      have hdot : dotProduct ej y = 0 := by
        have hejL0 : ej ∈ L0 := by
          exact Submodule.mem_sup.mpr ⟨0, L.zero_mem, ej, hejU, by simp⟩
        exact (dotProduct_comm ej y).trans (hyOrthL0 ej hejL0)
      simpa [ej, dotProduct] using hdot
    have hDotEq : dotProduct y a = dotProduct y z := by
      rw [dotProduct, dotProduct]
      refine Finset.sum_congr rfl ?_
      intro j hj
      by_cases hjUniv : I j = Set.univ
      · have hyj : y j = 0 := hyFreeZero j hjUniv
        simp [hyj]
      · have hSingle : Set.Subsingleton (I j) := by
          exact
            (subsingleton_or_univ_of_count_eq_zero
              I hCount j).resolve_right hjUniv
        have hzEq : z j = a j := hSingle (hzI j) (Classical.choose_spec (hI_nonempty j))
        simp [hzEq]
    simpa [hDotEq] using hzZero
  rcases Submodule.mem_sup.mp haL0 with ⟨z, hzL, u, huU, hEq⟩
  refine ⟨z, hzL, ?_⟩
  intro j
  by_cases hjUniv : I j = Set.univ
  · simpa [hjUniv]
  · have huj : u j = 0 := huU j hjUniv
    have hzEq : z j = a j := by
      have hCoord : z j + u j = a j := by
        simpa using congrArg (fun w => w j) hEq
      simpa [huj] using hCoord
    simpa [a, hzEq] using Classical.choose_spec (hI_nonempty j)

/-- For boxes with at most `n` coordinate intervals that are neither subsingletons nor whole
lines, absence of a strictly positive elementary orthogonal separator implies feasibility. -/
private lemma exists_mem_pi_of_no_elementary_separator_aux
    {N : ℕ} (n : ℕ) :
    ∀ (L : Submodule ℝ (Fin N → ℝ)) (I : Fin N → Set ℝ),
      nontrivialCoordCount I ≤ n →
      (∀ j, Set.OrdConnected (I j)) →
      (∀ j, (I j).Nonempty) →
      (∀ zStar : Fin N → ℝ,
        zStar ∈ orthogonalComplement N L →
        Submodule.IsElementaryVector (orthogonalComplement N L) zStar →
        ¬ (∀ z : Fin N → ℝ, (∀ j, z j ∈ I j) → 0 < dotProduct zStar z)) →
      ∃ z : Fin N → ℝ, z ∈ L ∧ ∀ j, z j ∈ I j := by
  induction n with
  | zero =>
    intro L I hCount hI_interval hI_nonempty hNoElemSep
    exact
      exists_mem_pi_of_no_elementary_separator_base
        L I hI_interval hI_nonempty (Nat.le_zero.mp hCount) hNoElemSep
  | succ n ih =>
    intro L I hCount hI_interval hI_nonempty hNoElemSep
    by_cases hCountZero : nontrivialCoordCount I = 0
    · exact
        exists_mem_pi_of_no_elementary_separator_base
          L I hI_interval hI_nonempty hCountZero hNoElemSep
    · have hCountPos : 0 < nontrivialCoordCount I :=
        Nat.pos_of_ne_zero hCountZero
      rcases exists_nontrivial_coord_of_count_pos I hCountPos with
        ⟨j0, hj0NonSub, hj0NotUniv⟩
      let Iuniv : Fin N → Set ℝ := Function.update I j0 Set.univ
      have hIuniv_interval : ∀ j, Set.OrdConnected (Iuniv j) := by
        intro j
        by_cases hj : j = j0
        · subst hj
          simpa [Iuniv] using (Set.ordConnected_univ : Set.OrdConnected (Set.univ : Set ℝ))
        · simpa [Iuniv, Function.update, hj] using hI_interval j
      have hIuniv_nonempty : ∀ j, (Iuniv j).Nonempty := by
        intro j
        by_cases hj : j = j0
        · subst hj
          simp [Iuniv]
        · simpa [Iuniv, Function.update, hj] using hI_nonempty j
      have hCountUnivLe :
          nontrivialCoordCount Iuniv ≤ n := by
        exact Nat.lt_succ_iff.mp <|
          lt_of_lt_of_le
            (nontrivialCoordCount_update_univ_lt
              (I := I) (j := j0) ⟨hj0NonSub, hj0NotUniv⟩)
            hCount
      have hNoElemSepUniv :
          ∀ zStar : Fin N → ℝ,
            zStar ∈ orthogonalComplement N L →
            Submodule.IsElementaryVector (orthogonalComplement N L) zStar →
            ¬ (∀ z : Fin N → ℝ, (∀ j, z j ∈ Iuniv j) → 0 < dotProduct zStar z) := by
        intro zStar hzStarOrth hzStarElem hPosUniv
        apply hNoElemSep zStar hzStarOrth hzStarElem
        intro z hzI
        exact hPosUniv z (by
          intro j
          by_cases hj : j = j0
          · subst hj
            simp [Iuniv]
          · simpa [Iuniv, Function.update, hj] using hzI j)
      rcases ih L Iuniv hCountUnivLe hIuniv_interval hIuniv_nonempty hNoElemSepUniv with
        ⟨zUniv, hzUnivL, hzUnivI⟩
      rcases (orthogonalComplement N L).exists_finite_elementaryRepresentatives with
        ⟨S, hSfin, hSelem, hScover⟩
      let τ := {y : Fin N → ℝ // y ∈ S ∧ y j0 ≠ 0}
      have hτ : Finite τ := (hSfin.subset fun _ hy ↦ hy.1 :
        {y : Fin N → ℝ | y ∈ S ∧ y j0 ≠ 0}.Finite).to_subtype
      let eNorm : τ → Fin N → ℝ := fun t => (-1 / t.1 j0) • t.1
      have heNormOrth :
          ∀ t : τ, eNorm t ∈ orthogonalComplement N L := by
        intro t
        exact (orthogonalComplement N L).smul_mem _
          ((hSelem t.1 t.2.1).2.1)
      have heNormElem :
          ∀ t : τ, Submodule.IsElementaryVector (orthogonalComplement N L) (eNorm t) := by
        intro t
        exact
          Submodule.IsElementaryVector.smul
            (div_ne_zero (by norm_num) t.2.2) (hSelem t.1 t.2.1)
      have hIIntersectReduction :
          ∀ t : τ,
            (I j0 ∩ Set.intervalBoxZeroProjection I j0 (eNorm t)).Nonempty := by
        intro t
        have hNotPos :
            ¬ (∀ z : Fin N → ℝ, (∀ j, z j ∈ I j) → 0 < dotProduct (eNorm t) z) :=
          hNoElemSep (eNorm t) (heNormOrth t) (heNormElem t)
        have hNotNegPos :
            ¬ (∀ z : Fin N → ℝ, (∀ j, z j ∈ I j) → 0 < dotProduct (-eNorm t) z) :=
          hNoElemSep (-eNorm t)
            ((orthogonalComplement N L).neg_mem (heNormOrth t))
            (Submodule.IsElementaryVector.neg (heNormElem t))
        rcases Set.exists_mem_pi_dotProduct_eq_zero_of_not_pos
            (I := I) hI_interval hI_nonempty hNotPos hNotNegPos with
          ⟨z, hzI, hzZero⟩
        refine ⟨z j0, hzI j0, ?_⟩
        exact ⟨z, rfl, (by
          intro k hk
          exact hzI k), hzZero⟩
      have hReductionPair :
          ∀ t1 t2 : τ,
            (Set.intervalBoxZeroProjection I j0 (eNorm t1) ∩
                Set.intervalBoxZeroProjection I j0 (eNorm t2)).Nonempty := by
        intro t1 t2
        refine ⟨zUniv j0, ?_, ?_⟩
        · refine ⟨zUniv, rfl, ?_, ?_⟩
          · intro k hk
            simpa [Iuniv, Function.update, hk] using hzUnivI k
          · exact heNormOrth t1 zUniv hzUnivL
        · refine ⟨zUniv, rfl, ?_, ?_⟩
          · intro k hk
            simpa [Iuniv, Function.update, hk] using hzUnivI k
          · exact heNormOrth t2 zUniv hzUnivL
      let K : Option τ → Set ℝ
        | none => I j0
        | some t => Set.intervalBoxZeroProjection I j0 (eNorm t)
      have hKnonempty :
          (⋂ o : Option τ, K o).Nonempty := by
        refine @Set.OrdConnected.nonempty_iInter_of_inter_nonempty
          (Option τ) (inferInstance : Finite (Option τ)) K ?_ ?_
        · intro o
          cases o with
          | none =>
              exact hI_interval j0
          | some t =>
              exact
                Set.ordConnected_intervalBoxZeroProjection
                  I j0 (eNorm t) hI_interval
        · intro o1 o2
          cases o1 with
          | none =>
              cases o2 with
              | none =>
                  simpa [K, Set.inter_self] using (hI_nonempty j0)
              | some t =>
                  simpa [K] using hIIntersectReduction t
          | some t1 =>
              cases o2 with
              | none =>
                  simpa [K, Set.inter_comm] using hIIntersectReduction t1
              | some t2 =>
                  simpa [K] using hReductionPair t1 t2
      rcases hKnonempty with ⟨α, hαK⟩
      have hαKall : ∀ o : Option τ, α ∈ K o := by
        simpa [Set.mem_iInter] using hαK
      have hαI : α ∈ I j0 := by
        simpa [K] using hαKall none
      have hαReduction :
          ∀ t : τ,
            α ∈ Set.intervalBoxZeroProjection I j0 (eNorm t) := by
        intro t
        simpa [K] using hαKall (some t)
      let Ising : Fin N → Set ℝ := Function.update I j0 ({α} : Set ℝ)
      have hIsing_interval : ∀ j, Set.OrdConnected (Ising j) := by
        intro j
        by_cases hj : j = j0
        · subst hj
          simpa [Ising] using (Set.ordConnected_singleton (a := α))
        · simpa [Ising, Function.update, hj] using hI_interval j
      have hIsing_nonempty : ∀ j, (Ising j).Nonempty := by
        intro j
        by_cases hj : j = j0
        · subst hj
          simp [Ising]
        · simpa [Ising, Function.update, hj] using hI_nonempty j
      have hCountSingLe :
          nontrivialCoordCount Ising ≤ n := by
        exact Nat.lt_succ_iff.mp <|
          lt_of_lt_of_le
            (nontrivialCoordCount_update_singleton_lt
              (I := I) (j := j0) (α := α) ⟨hj0NonSub, hj0NotUniv⟩)
            hCount
      have hNoElemSepSing :
          ∀ zStar : Fin N → ℝ,
            zStar ∈ orthogonalComplement N L →
            Submodule.IsElementaryVector (orthogonalComplement N L) zStar →
            ¬ (∀ z : Fin N → ℝ, (∀ j, z j ∈ Ising j) → 0 < dotProduct zStar z) := by
        intro zStar hzStarOrth hzStarElem hPosSing
        by_cases hzj0 : zStar j0 = 0
        · have hPosUniv :
            (∀ z : Fin N → ℝ, (∀ j, z j ∈ Iuniv j) → 0 < dotProduct zStar z) := by
            intro z hzIuniv
            let z' : Fin N → ℝ := Function.update z j0 α
            have hz'I :
                ∀ j, z' j ∈ Ising j := by
              intro j
              by_cases hj : j = j0
              · subst hj
                simp [z', Ising]
              · simpa [z', Ising, Iuniv, Function.update, hj] using hzIuniv j
            have hDotEq : dotProduct zStar z' = dotProduct zStar z := by
              rw [dotProduct, dotProduct]
              refine Finset.sum_congr rfl ?_
              intro j hj
              by_cases hji : j = j0
              · subst hji
                simp [z', hzj0]
              · simp [z', Function.update, hji]
            have hPos := hPosSing z' hz'I
            simpa [hDotEq] using hPos
          exact hNoElemSepUniv zStar hzStarOrth hzStarElem hPosUniv
        · rcases hScover zStar hzStarElem with ⟨yRep, hyRepS, c, hc, hzEq⟩
          have hyRepj0 : yRep j0 ≠ 0 := by
            intro hyZero
            have hCoord : zStar j0 = c * yRep j0 := by
              simpa [Pi.smul_apply, smul_eq_mul] using congrArg (fun w => w j0) hzEq
            exact hzj0 (by simpa [hyZero] using hCoord)
          let t : τ := ⟨yRep, ⟨hyRepS, hyRepj0⟩⟩
          rcases hαReduction t with ⟨z, hzj0Alpha, hzRestI, hzZero⟩
          have hzI :
              ∀ j, z j ∈ Ising j := by
            intro j
            by_cases hj : j = j0
            · subst hj
              simpa [Ising, hzj0Alpha]
            · simpa [Ising, Function.update, hj] using hzRestI j hj
          have hyRepEq : yRep = (-(yRep j0)) • eNorm t := by
            ext k
            dsimp [eNorm, t]
            simp [Pi.smul_apply, smul_eq_mul]
            field_simp [hyRepj0]
          have hyRepZero : dotProduct yRep z = 0 := by
            have hEqDot :
                dotProduct yRep z = dotProduct ((-(yRep j0)) • eNorm t) z := by
              exact congrArg (fun w => dotProduct w z) hyRepEq
            calc
              dotProduct yRep z = dotProduct ((-(yRep j0)) • eNorm t) z := hEqDot
              _ = (-(yRep j0)) * dotProduct (eNorm t) z := by
                    simp [smul_eq_mul]
              _ = 0 := by simp [hzZero]
          have hzStarZero : dotProduct zStar z = 0 := by
            calc
              dotProduct zStar z = dotProduct (c • yRep) z := by rw [hzEq]
              _ = c * dotProduct yRep z := by simp [smul_dotProduct, smul_eq_mul]
              _ = 0 := by simp [hyRepZero]
          have hPos := hPosSing z hzI
          have : (0 : ℝ) < 0 := by simpa [hzStarZero] using hPos
          exact (lt_irrefl (0 : ℝ)) this
      rcases ih L Ising hCountSingLe hIsing_interval hIsing_nonempty hNoElemSepSing with
        ⟨z, hzL, hzIsing⟩
      refine ⟨z, hzL, ?_⟩
      intro j
      by_cases hj : j = j0
      · have hzAlpha : z j = α := by
          simpa [Ising, Function.update, hj] using hzIsing j
        have hαIj : α ∈ I j := by
          simpa [hj] using hαI
        exact hzAlpha ▸ hαIj
      · simpa [Ising, Function.update, hj] using hzIsing j

/-- A box of nonempty order-connected real sets meets `L` if every elementary vector of
the orthogonal complement of `L` fails to have strictly positive dot product throughout
the box. -/
lemma Submodule.exists_mem_pi_of_no_elementary_separator
    {N : ℕ} (L : Submodule ℝ (Fin N → ℝ)) (I : Fin N → Set ℝ)
    (hI_interval : ∀ j, Set.OrdConnected (I j))
    (hI_nonempty : ∀ j, (I j).Nonempty)
    (hNoElemSep :
      ∀ zStar : Fin N → ℝ,
        zStar ∈ orthogonalComplement N L →
        Submodule.IsElementaryVector (orthogonalComplement N L) zStar →
        ¬ (∀ z : Fin N → ℝ, (∀ j, z j ∈ I j) → 0 < dotProduct zStar z)) :
    ∃ z : Fin N → ℝ, z ∈ L ∧ ∀ j, z j ∈ I j := by
  exact
    exists_mem_pi_of_no_elementary_separator_aux
      (n := nontrivialCoordCount I)
      L I (le_rfl : nontrivialCoordCount I ≤
        nontrivialCoordCount I)
      hI_interval hI_nonempty hNoElemSep

/-- Let `L` be a subspace of `ℝ^N`, and let `I₁, ..., I_N` be nonempty real
intervals. Then exactly one of the following holds: (a) there exists `z ∈ L` with `z_j ∈ I_j`
for every `j`; (b) there exists `z⋆ ∈ Lᗮ` such that `ζ₁⋆ I₁ + ··· + ζ_N⋆ I_N > 0`, meaning
strict positivity of `dotProduct z⋆ z` for every choice `z_j ∈ I_j`. If (b) holds, `z⋆` may
be chosen to be an elementary vector of `Lᗮ`. -/
theorem Submodule.intervalBox_alternative_with_elementary_separator
    {N : ℕ} (L : Submodule ℝ (Fin N → ℝ)) (I : Fin N → Set ℝ)
    (hI_interval : ∀ j, Set.OrdConnected (I j))
    (hI_nonempty : ∀ j, (I j).Nonempty) :
    (((∃ z : Fin N → ℝ, z ∈ L ∧ ∀ j, z j ∈ I j) ∨
        ∃ zStar : Fin N → ℝ,
          zStar ∈ orthogonalComplement N L ∧
            (∀ z : Fin N → ℝ, (∀ j, z j ∈ I j) → 0 < dotProduct zStar z)) ∧
      ¬((∃ z : Fin N → ℝ, z ∈ L ∧ ∀ j, z j ∈ I j) ∧
        ∃ zStar : Fin N → ℝ,
          zStar ∈ orthogonalComplement N L ∧
            (∀ z : Fin N → ℝ, (∀ j, z j ∈ I j) → 0 < dotProduct zStar z)) ∧
      ((∃ zStar : Fin N → ℝ,
          zStar ∈ orthogonalComplement N L ∧
            (∀ z : Fin N → ℝ, (∀ j, z j ∈ I j) → 0 < dotProduct zStar z)) →
        ∃ zStar : Fin N → ℝ,
          zStar ∈ orthogonalComplement N L ∧
            Submodule.IsElementaryVector (orthogonalComplement N L) zStar ∧
            (∀ z : Fin N → ℝ, (∀ j, z j ∈ I j) → 0 < dotProduct zStar z))) := by
  refine ⟨?_, ?_, ?_⟩
  · by_cases hPrimal : ∃ z : Fin N → ℝ, z ∈ L ∧ ∀ j, z j ∈ I j
    · exact Or.inl hPrimal
    · right
      have hdisjoint : Disjoint (L : Set (Fin N → ℝ)) (Set.univ.pi I) :=
        Set.disjoint_left.mpr fun z hzL hzI ↦ hPrimal ⟨z, hzL, Set.mem_univ_pi.mp hzI⟩
      obtain ⟨b, hb, hsep⟩ :=
        L.exists_pos_dotProduct_of_disjoint_pi I hI_interval hI_nonempty hdisjoint
      exact ⟨b, hb, fun z hz ↦ hsep z (Set.mem_univ_pi.mpr hz)⟩
  · rintro ⟨⟨z, hzL, hzI⟩, zStar, hzStarOrth, hSep⟩
    exact (hSep z hzI).ne' (hzStarOrth z hzL)
  · intro hSepExists
    by_contra hNoElemExists
    have hNoElemSep :
        ∀ zStar : Fin N → ℝ,
          zStar ∈ orthogonalComplement N L →
          Submodule.IsElementaryVector (orthogonalComplement N L) zStar →
          ¬ (∀ z : Fin N → ℝ, (∀ j, z j ∈ I j) → 0 < dotProduct zStar z) := by
      intro zStar hzStarOrth hzStarElem hSep
      exact hNoElemExists ⟨zStar, hzStarOrth, hzStarElem, hSep⟩
    rcases L.exists_mem_pi_of_no_elementary_separator
        I hI_interval hI_nonempty hNoElemSep with
      ⟨z, hzL, hzI⟩
    rcases hSepExists with ⟨zStar, hzStarOrth, hSep⟩
    exact (hSep z hzI).ne' (hzStarOrth z hzL)

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Qiming Dai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.RecessionCone.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar

/-!
# Weighted sums with recession cones at zero weights

A recession-weighted Minkowski sum uses a scaled set at each nonzero weight
and its recession cone at each zero weight. For nonempty sets with a common
recession cone and nonnegative weights summing to one, a positive-weight
summand absorbs the contributions at zero weights. Linear equivalences
preserve the construction.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 9.
-/

public section

open scoped Pointwise BigOperators

namespace Set

/-- The finite weighted sum of a family of sets, using the recession cone of each set
whose coefficient is zero and the scalar multiple of each set whose coefficient is nonzero. -/
@[expose] def recessionWeightedSum {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (C : ι → Set E) (lam : ι → ℝ) : Set E :=
  {x | ∃ y : ι → E,
    (∀ i, y i ∈ (if lam i = 0 then rayRecessionCone ℝ (C i) else lam i • C i)) ∧
      x = ∑ i, y i}

/-- A recession-weighted sum is the finite Minkowski sum of the recession cones at zero
coefficients and the scaled sets at nonzero coefficients. -/
theorem recessionWeightedSum_eq_sum {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (C : ι → Set E) (lam : ι → ℝ) :
    recessionWeightedSum C lam =
      ∑ i, (if lam i = 0 then rayRecessionCone ℝ (C i) else lam i • C i) := by
  ext x
  rw [mem_finsetSum]
  constructor
  · rintro ⟨y, hy, hsum⟩
    exact ⟨y, fun {i} _ => hy i, hsum.symm⟩
  · rintro ⟨y, hy, hsum⟩
    exact ⟨y, fun i => hy (Finset.mem_univ i), hsum.symm⟩

/-- Adding the recession cone of a set to a positive scalar multiple of the set leaves
that multiple unchanged. -/
lemma recessionCone_add_pos_smul_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : Set E) {t : ℝ} (ht : 0 < t) :
    rayRecessionCone ℝ C + t • C = t • C := by
  apply Subset.antisymm
  · rintro x hx
    rcases mem_add.mp hx with ⟨k, hk, y, hy, rfl⟩
    rcases mem_smul_set.mp hy with ⟨c, hc, rfl⟩
    refine mem_smul_set.mpr ⟨c + t⁻¹ • k, hk hc t⁻¹ (inv_nonneg.mpr ht.le), ?_⟩
    rw [smul_add, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, add_comm]
  · intro x hx
    exact mem_add.mpr ⟨0, zero_mem_rayRecessionCone, x, hx, zero_add x⟩

/-- A weighted recession-cone sum can be reduced to the usual weighted sum. -/
lemma mem_weightedSum_of_mem_recessionWeightedSum {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (C : ι → Set (E)) (K : Set (E))
    (hCne : ∀ i, Set.Nonempty (C i))
    (hK : ∀ i, Set.rayRecessionCone ℝ (C i) = K) {lam : ι → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1)
    {x : E}
    (hx : x ∈ ∑ i, (if lam i = 0 then K else lam i • C i)) :
    x ∈ ∑ i, lam i • C i := by
  classical
  rcases
      (Set.mem_finsetSum (t := (Finset.univ : Finset (ι)))
        (f := fun i => (if lam i = 0 then K else lam i • C i)) (a := x)).1 hx with
    ⟨y, hy, hsumy⟩
  have hsum_ne : (∑ i, lam i) ≠ 0 := by
    simp [hsum]
  obtain ⟨i0, _, hne0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  have hpos : 0 < lam i0 := lt_of_le_of_ne (hlam i0) (Ne.symm hne0)
  let sK : Finset (ι) := Finset.univ.filter fun i => lam i = 0
  let sPos : Finset (ι) := Finset.univ.filter fun i => lam i ≠ 0
  let k : E := Finset.sum sK (fun i => y i)
  let ypos : ι → E := fun i => if lam i = 0 then 0 else y i
  have hyK : ∀ i ∈ sK, y i ∈ Set.rayRecessionCone ℝ (C i0) := by
    intro i hi
    have hzero : lam i = 0 := (Finset.mem_filter.mp hi).2
    have hyi : y i ∈ K := by
      have hyi' := hy (i := i) (by simp)
      simpa [hzero] using hyi'
    simpa [hK i0] using hyi
  have hkrec : k ∈ Set.rayRecessionCone ℝ (C i0) := by
    have hkrec' :
        (Finset.sum sK (fun i => y i)) ∈ Set.rayRecessionCone ℝ (C i0) :=
      sum_mem (S := Set.rayRecessionPointedCone ℝ (C i0)) hyK
    simpa [k] using hkrec'
  have hkK : k ∈ K := by
    simpa [hK i0] using hkrec
  have hypos_mem :
      ∀ i ∈ (Finset.univ : Finset (ι)), ypos i ∈ lam i • C i := by
    intro i hi
    by_cases hzero : lam i = 0
    · rcases hCne i with ⟨c, hc⟩
      have hmem : (0 : E) ∈ lam i • C i := by
        refine Set.mem_smul_set.2 ?_
        refine ⟨c, hc, ?_⟩
        simp [hzero]
      simpa [ypos, hzero] using hmem
    · have hyi : y i ∈ lam i • C i := by
        have hyi' := hy (i := i) (by simp)
        simpa [hzero] using hyi'
      simpa [ypos, hzero] using hyi
  have hypos_sum_mem :
      (∑ i, ypos i) ∈ ∑ i, lam i • C i := by
    refine (Set.mem_finsetSum (t := (Finset.univ : Finset (ι)))
      (f := fun i => lam i • C i) (a := ∑ i, ypos i)).2 ?_
    refine ⟨ypos, ?_, rfl⟩
    intro i hi
    exact hypos_mem i hi
  have hsum_split :
      (∑ i, y i) = k + Finset.sum sPos (fun i => y i) := by
    have h :=
      (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (ι)))
        (p := fun i => lam i = 0) (f := fun i => y i))
    have h' :
        (∑ i, y i) =
          Finset.sum sK (fun i => y i) + Finset.sum sPos (fun i => y i) := by
      simpa [sK, sPos] using h.symm
    simpa [k] using h'
  have hsum_ypos : Finset.sum sPos (fun i => y i) = ∑ i, ypos i := by
    have h :=
      (Finset.sum_filter (s := (Finset.univ : Finset (ι)))
        (p := fun i => lam i ≠ 0) (f := fun i => y i))
    have h' : (∑ i, if lam i ≠ 0 then y i else 0) = ∑ i, ypos i := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      by_cases hzero : lam i = 0
      · simp [ypos, hzero]
      · simp [ypos, hzero]
    have h'' : Finset.sum sPos (fun i => y i) = ∑ i, if lam i ≠ 0 then y i else 0 := by
      simpa [sPos] using h
    exact h''.trans h'
  have hx_eq : x = k + ∑ i, ypos i := by
    calc
      x = ∑ i, y i := by simpa using hsumy.symm
      _ = k + Finset.sum sPos (fun i => y i) := hsum_split
      _ = k + ∑ i, ypos i := by simp [hsum_ypos]
  have hxmemKsum : x ∈ K + ∑ i, lam i • C i := by
    refine Set.mem_add.2 ?_
    refine ⟨k, hkK, ∑ i, ypos i, hypos_sum_mem, ?_⟩
    simp [hx_eq]
  have hsum_sets :
      K + ∑ i, lam i • C i = ∑ i, lam i • C i := by
    have hsplit :
        ∑ i, lam i • C i =
          lam i0 • C i0 + Finset.sum (Finset.univ.erase i0) (fun i => lam i • C i) := by
      symm
      exact
        (Finset.add_sum_erase (s := (Finset.univ : Finset (ι)))
          (f := fun i => lam i • C i) (a := i0) (by simp))
    calc
      K + ∑ i, lam i • C i =
          K + (lam i0 • C i0 +
            Finset.sum (Finset.univ.erase i0) (fun i => lam i • C i)) := by
        simp [hsplit]
      _ = (K + lam i0 • C i0) +
            Finset.sum (Finset.univ.erase i0) (fun i => lam i • C i) := by
        ac_rfl
      _ = lam i0 • C i0 +
            Finset.sum (Finset.univ.erase i0) (fun i => lam i • C i) := by
        rw [← hK i0, recessionCone_add_pos_smul_eq (C i0) hpos]
      _ = ∑ i, lam i • C i := by
        simp [hsplit]
  simpa [hsum_sets] using hxmemKsum

/-- The sum of a nonempty family of equal recession cones is the cone. -/
lemma sum_recessionCones_eq_of_common {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (C : ι → Set (E)) (K : Set (E))
    (hK : ∀ i, Set.rayRecessionCone ℝ (C i) = K) (hne : Nonempty ι) :
    (∑ i, Set.rayRecessionCone ℝ (C i)) = K := by
  classical
  obtain ⟨i0⟩ := hne
  apply Set.Subset.antisymm
  · intro x hx
    rcases
        (Set.mem_finsetSum (t := (Finset.univ : Finset (ι)))
          (f := fun i => Set.rayRecessionCone ℝ (C i)) (a := x)).1 hx with
      ⟨z, hz, hsum⟩
    have hzK : ∀ i ∈ (Finset.univ : Finset (ι)), z i ∈ Set.rayRecessionCone ℝ (C i0) := by
      intro i hi
      have hz' : z i ∈ Set.rayRecessionCone ℝ (C i) := by
        simpa using (hz (i := i) (by simp))
      have hzK' : z i ∈ K := by
        simpa [hK i] using hz'
      simpa [hK i0] using hzK'
    have hsumK :
        (Finset.sum (Finset.univ : Finset (ι)) (fun i => z i)) ∈
          Set.rayRecessionCone ℝ (C i0) :=
      sum_mem (S := Set.rayRecessionPointedCone ℝ (C i0)) hzK
    have hxrec : x ∈ Set.rayRecessionCone ℝ (C i0) := by
      simpa [hsum] using hsumK
    simpa [hK i0] using hxrec
  · intro x hxK
    have hxrec0 : x ∈ Set.rayRecessionCone ℝ (C i0) := by
      simpa [hK i0] using hxK
    have hzero : ∀ i, (0 : E) ∈ Set.rayRecessionCone ℝ (C i) := by
      intro i
      exact Set.zero_mem_rayRecessionCone
    refine (Set.mem_finsetSum (t := (Finset.univ : Finset (ι)))
      (f := fun i => Set.rayRecessionCone ℝ (C i)) (a := x)).2 ?_
    refine ⟨fun i => if i = i0 then x else 0, ?_, ?_⟩
    · intro i hi
      by_cases h : i = i0
      · subst h
        simpa using hxrec0
      · have h0 : (0 : E) ∈ Set.rayRecessionCone ℝ (C i) := hzero i
        simpa [h] using h0
    · simp

/-- A real linear equivalence carries a recession-weighted sum to the
recession-weighted sum of the image sets with the same coefficients. -/
theorem image_recessionWeightedSum {ι E F : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (e : E ≃ₗ[ℝ] F) (C : ι → Set E) (lam : ι → ℝ) :
    e '' recessionWeightedSum C lam = recessionWeightedSum (fun i => e '' C i) lam := by
  simp only [recessionWeightedSum_eq_sum]
  rw [show e '' (∑ i, if lam i = 0 then rayRecessionCone ℝ (C i) else lam i • C i) =
      ∑ i, e '' (if lam i = 0 then rayRecessionCone ℝ (C i) else lam i • C i) from
    image_finsetSum e.toAddEquiv Finset.univ _]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : lam i = 0
  · simpa only [ite_eq_left hi] using (rayRecessionCone_image_linearEquiv e (C i)).symm
  · simp only [ite_eq_right hi]
    exact image_smul_comm e (lam i) (C i) (e.map_smul (lam i))

/-- Pulling back a recession-weighted sum of image sets under the same real
linear equivalence recovers the original recession-weighted sum. -/
theorem preimage_recessionWeightedSum_image {ι E F : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (e : E ≃ₗ[ℝ] F) (C : ι → Set E) (lam : ι → ℝ) :
    e ⁻¹' recessionWeightedSum (fun i => e '' C i) lam = recessionWeightedSum C lam := by
  rw [← image_recessionWeightedSum e C lam, preimage_image_eq _ e.injective]

end Set

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Qiming Dai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.InfimalConvolution
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.Blocks

/-!
# Infimal convolution as an infimum along a linear map

The block-sum map sends a tuple of real coordinate vectors to their sum.
The finite-family infimal convolution is the infimum of the sum of the
corresponding function values on each fiber of this map. A second lemma
transfers a sign condition on sums of function values for a tuple and its
negative into a condition excluding the kernel of the block-sum map.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 9.
-/

public section

/-- The infimal convolution family is the linear-map infimum for the block sum. -/
lemma infimalConvolutionFamily_eq_Ah {n m : Nat}
    (f : Fin m → (Fin n → Real) → EReal) :
    let e := blockEquivFun (n := n) (m := m)
    let A := (sumLinearMapFun (n := n) (m := m)).comp e.toLinearMap
    let h : (Fin (m * n) → Real) → EReal :=
      fun x => Finset.univ.sum (fun i => f i ((e x) i))
    let Ah : (Fin n → Real) → EReal :=
      fun y => sInf { z : EReal | ∃ x : Fin (m * n) → Real, A x = y ∧ z = h x }
    Ah = infimalConvolutionFamily f := by
  classical
  intro e A h Ah
  funext y
  have hset :
      { z : EReal | ∃ x : Fin (m * n) → Real, A x = y ∧ z = h x } =
        { z : EReal |
          ∃ x' : Fin m → (Fin n → Real),
            Finset.univ.sum (fun i => x' i) = y ∧
              z = Finset.univ.sum (fun i => f i (x' i)) } := by
    ext z
    constructor
    · rintro ⟨x, hxA, rfl⟩
      refine ⟨e x, ?_, ?_⟩
      · simpa [A, sumLinearMapFun] using hxA
      · simp [h]
    · rintro ⟨x', hsum, rfl⟩
      refine ⟨e.symm x', ?_, ?_⟩
      · simpa [A, sumLinearMapFun] using hsum
      · simp [h]
  rw [infimalConvolutionFamily_apply]
  change sInf _ = sInf _
  rw [hset]

/-- A sign condition that forces a coordinate sum to be nonzero also excludes the kernel
of the flattened block-sum map after reindexing. -/
lemma hA_from_hzero {n m : Nat}
    {f0_plus : Fin m → (Fin n → Real) → EReal}
    (hzero :
      ∀ z : Fin m → (Fin n → Real),
        (Finset.univ.sum (fun i => f0_plus i (z i)) ≤ (0 : EReal)) →
        (Finset.univ.sum (fun i => f0_plus i (-(z i))) > (0 : EReal)) →
        (Finset.univ.sum (fun i => z i) ≠ (0 : Fin n → Real))) :
    let e := blockEquivFun (n := n) (m := m)
    let A := (sumLinearMapFun (n := n) (m := m)).comp e.toLinearMap
    let h0_plus : (Fin (m * n) → Real) → EReal :=
      fun x => Finset.univ.sum (fun i => f0_plus i ((e x) i))
    ∀ z : Fin (m * n) → Real,
      h0_plus z ≤ (0 : EReal) →
      h0_plus (-z) > (0 : EReal) → A z ≠ 0 := by
  classical
  intro e A h0_plus z hzle hzgt
  have hzle' :
      Finset.univ.sum (fun i => f0_plus i ((e z) i)) ≤ (0 : EReal) := by
    simpa [h0_plus] using hzle
  have hzgt' :
      Finset.univ.sum (fun i => f0_plus i (-(e z i))) > (0 : EReal) := by
    have hzgt'' :
        Finset.univ.sum (fun i => f0_plus i ((e (-z)) i)) > (0 : EReal) := by
      simpa [h0_plus] using hzgt
    have hneg : e (-z) = - e z := by
      simp
    simpa [hneg] using hzgt''
  have hsum_ne :
      Finset.univ.sum (fun i => (e z) i) ≠ (0 : Fin n → Real) :=
    hzero (e z) hzle' hzgt'
  have hAz : A z = Finset.univ.sum (fun i => (e z) i) := by
    simp [A, sumLinearMapFun]
  intro hAz0
  apply hsum_ne
  simpa [hAz] using hAz0

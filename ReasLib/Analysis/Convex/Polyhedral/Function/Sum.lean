/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polyhedral.Function.Add
import ReasLib.Analysis.Convex.Function.Pointwise
import ReasLib.Data.EReal.FiniteSum
import Mathlib.Data.Fintype.EquivFin

/-!
# Finite sums of polyhedral convex functions

A nonempty finite family of proper polyhedral convex functions has a polyhedral
pointwise sum if their effective domains share a point. This also applies to
a nonempty selection of the summands when the selected effective domains have
a common point.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 20.
-/

public section

open scoped BigOperators

namespace IsPolyhedralConvexFunction

/-- The pointwise sum of a nonempty finite family of proper polyhedral convex
functions with a common effective-domain point is polyhedral. -/
lemma sum_of_common_domain
    {n m : ℕ} (f : Fin m → (Fin n → ℝ) → EReal)
    (hpoly : ∀ i, IsPolyhedralConvexFunction n (f i))
    (hproper : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hdom :
      Set.Nonempty
        (⋂ i : Fin m, effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i)))
    (hmPos : 0 < m) :
    IsPolyhedralConvexFunction n (fun x => ∑ i, f i x) := by
  classical
  cases m with
  | zero =>
      exact (Nat.not_lt_zero 0 hmPos).elim
  | succ m =>
      cases m with
      | zero =>
          simpa using hpoly (0 : Fin 1)
      | succ k =>
          let fTail : Fin (k + 1) → (Fin n → ℝ) → EReal := fun j => f (Fin.succ j)
          have hpolyTail : ∀ j, IsPolyhedralConvexFunction n (fTail j) := by
            intro j
            simpa [fTail] using hpoly (Fin.succ j)
          have hproperTail :
              ∀ j, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fTail j) := by
            intro j
            simpa [fTail] using hproper (Fin.succ j)
          have hdomTail :
              Set.Nonempty
                (⋂ j : Fin (k + 1),
                  effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fTail j)) := by
            obtain ⟨x, hx⟩ := hdom
            exact ⟨x, Set.mem_iInter.mpr fun j => Set.mem_iInter.mp hx j.succ⟩
          have hmTailPos : 0 < k + 1 := Nat.succ_pos _
          have hpolyTailSum :
              IsPolyhedralConvexFunction n (fun x => ∑ j : Fin (k + 1), fTail j x) :=
            sum_of_common_domain
              (f := fTail) (hpoly := hpolyTail) (hproper := hproperTail)
              (hdom := hdomTail) (hmPos := hmTailPos)
          have hpolyAdd :
              IsPolyhedralConvexFunction n
                (fun x => f 0 x + ∑ j : Fin (k + 1), fTail j x) := by
            exact
              IsPolyhedralConvexFunction.add_of_proper
                (hpoly (0 : Fin (k + 2))) hpolyTailSum
                (hproper (0 : Fin (k + 2)))
                (by
                  obtain ⟨x, hx⟩ := hdomTail
                  exact properConvexFunctionOn_sum_of_exists_ne_top hproperTail
                    ⟨x, EReal.finset_sum_ne_top _ _ fun j _ =>
                      mem_effectiveDomain_imp_ne_top (Set.mem_iInter.mp hx j)⟩)
          have hsumRewrite :
              (fun x => ∑ i : Fin (k + 2), f i x) =
                (fun x => f 0 x + ∑ j : Fin (k + 1), fTail j x) := by
            funext x
            simp [fTail, Fin.sum_univ_succ]
          simpa [hsumRewrite] using hpolyAdd

/-- The sum of a nonempty selection of proper polyhedral convex functions with
a common effective-domain point is polyhedral. -/
lemma sum_filter_of_common_domain
    {n m : ℕ} (f : Fin m → (Fin n → ℝ) → EReal) (Ipoly : Set (Fin m))
    [DecidablePred (fun i : Fin m => i ∈ Ipoly)]
    (hpolyMem : ∀ i : Fin m, i ∈ Ipoly → IsPolyhedralConvexFunction n (f i))
    (hproper : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (f i))
    (hdom :
      Set.Nonempty
        (⋂ i : {i : Fin m // i ∈ Ipoly},
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) (f i)))
    (hIpolyNonempty : Ipoly ≠ ∅) :
    IsPolyhedralConvexFunction n
      (fun x => ∑ i ∈ Finset.univ.filter (fun i : Fin m => i ∈ Ipoly), f i x) := by
  classical
  let J : Type := {i : Fin m // i ∈ Ipoly}
  let fJ : J → (Fin n → ℝ) → EReal := fun j => f j.1
  let k : ℕ := Fintype.card J
  let eJ : J ≃ Fin k := Fintype.equivFin J
  let fFin : Fin k → (Fin n → ℝ) → EReal := fun i => fJ (eJ.symm i)
  have hpolyJ : ∀ j : J, IsPolyhedralConvexFunction n (fJ j) := by
    intro j
    simpa [fJ] using hpolyMem j.1 j.2
  have hpolyFin : ∀ i : Fin k, IsPolyhedralConvexFunction n (fFin i) := by
    intro i
    simpa [fFin] using hpolyJ (eJ.symm i)
  have hproperFin :
      ∀ i : Fin k, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fFin i) := by
    intro i
    simpa [fFin] using hproper (eJ.symm i).1
  have hdomFin :
      Set.Nonempty
        (⋂ i : Fin k, effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fFin i)) := by
    rcases hdom with ⟨x0, hx0⟩
    refine ⟨x0, ?_⟩
    refine Set.mem_iInter.2 ?_
    intro i
    simpa [fFin] using (Set.mem_iInter.mp hx0) (eJ.symm i)
  have hkPos : 0 < k := by
    rcases Set.nonempty_iff_ne_empty.mpr hIpolyNonempty with ⟨i0, hi0⟩
    have hJnonempty : Nonempty J := ⟨⟨i0, hi0⟩⟩
    simpa [k] using (Fintype.card_pos_iff.mpr hJnonempty)
  have hpolySumFin :
      IsPolyhedralConvexFunction n (fun x => ∑ i : Fin k, fFin i x) :=
    sum_of_common_domain
      (f := fFin) (hpoly := hpolyFin) (hproper := hproperFin)
      (hdom := hdomFin) (hmPos := hkPos)
  have hsumFinToJ :
      (fun x => ∑ i : Fin k, fFin i x) = (fun x => ∑ j : J, fJ j x) := by
    funext x
    have hsumEq :=
      Fintype.sum_equiv eJ
        (fun j : J => fJ j x)
        (fun i : Fin k => fJ (eJ.symm i) x)
        (by intro j; simp)
    simpa [fFin] using hsumEq.symm
  have hsumJToFilter :
      (fun x => ∑ j : J, fJ j x) =
        (fun x => ∑ i ∈ Finset.univ.filter (fun i : Fin m => i ∈ Ipoly), f i x) := by
    funext x
    simpa [J, fJ] using
      (Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset (Fin m)))
        (p := fun i : Fin m => i ∈ Ipoly)
        (f := fun i : Fin m => f i x))
  have hsumFinToFilter :
      (fun x => ∑ i : Fin k, fFin i x) =
        (fun x => ∑ i ∈ Finset.univ.filter (fun i : Fin m => i ∈ Ipoly), f i x) :=
    hsumFinToJ.trans hsumJToFilter
  simpa [hsumFinToFilter] using hpolySumFin

end IsPolyhedralConvexFunction

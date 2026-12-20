/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Translation of extended-real infima and suprema

Adding a finite real constant commutes with arbitrary indexed infima
and suprema in `EReal`. These identities move a term independent of
the index through the extrema in the conjugacy formulas for convex
bifunctions.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 30,
  for the bifunction conjugacy application.
-/

public section

namespace EReal

/-- Adding a real number commutes with any indexed infimum in the extended reals. -/
lemma real_add_iInf {α : Sort*} (c : ℝ) (f : α → EReal) :
    ((c : EReal) + iInf f) = iInf (fun a => ((c : EReal) + f a)) := by
  apply le_antisymm
  · refine le_iInf ?_
    intro a
    simpa [add_comm] using add_le_add_right (iInf_le f a) ((c : EReal))
  · have htmp : iInf (fun a => ((c : EReal) + f a)) - c ≤ iInf f := by
      refine le_iInf ?_
      intro a
      exact (EReal.sub_le_iff_le_add (h₁ := Or.inl (by simp)) (h₂ := Or.inl (by simp))).2 <|
        by simpa [add_comm] using (iInf_le (fun a => ((c : EReal) + f a)) a)
    have hfinal : iInf (fun a => ((c : EReal) + f a)) ≤ iInf f + c :=
      (EReal.sub_le_iff_le_add (h₁ := Or.inl (by simp)) (h₂ := Or.inl (by simp))).1 htmp
    simpa [add_comm] using hfinal

/-- Adding a real number commutes with any indexed supremum in the extended reals. -/
lemma real_add_iSup {α : Sort*} (c : ℝ) (f : α → EReal) :
    ((c : EReal) + iSup f) = iSup (fun a => ((c : EReal) + f a)) := by
  apply le_antisymm
  · have htmp : iSup f ≤ iSup (fun a => ((c : EReal) + f a)) - c := by
      refine iSup_le ?_
      intro a
      exact (EReal.le_sub_iff_add_le (hb := Or.inl (by simp)) (ht := Or.inl (by simp))).2 <|
        by simpa [add_comm] using (le_iSup (fun a => ((c : EReal) + f a)) a)
    have hfinal : iSup f + c ≤ iSup (fun a => ((c : EReal) + f a)) :=
      (EReal.le_sub_iff_add_le (hb := Or.inl (by simp)) (ht := Or.inl (by simp))).1 htmp
    simpa [add_comm] using hfinal
  · refine iSup_le ?_
    intro a
    simpa [add_comm] using add_le_add_right (le_iSup f a) ((c : EReal))

end EReal

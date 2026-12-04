module

public import Mathlib.Topology.Instances.EReal.Lemmas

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

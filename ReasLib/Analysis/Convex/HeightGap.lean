module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Set.Prod

@[expose] public section

namespace Set

variable {E : Type*}

/-- The lower cylinder over `C` consists of the real heights at most the infimum
of `f` on `C`. -/
def restrictedLowerCylinder (f : E → EReal) (C : Set E) : Set (E × ℝ) :=
  {p | p.1 ∈ C ∧ (p.2 : EReal) ≤ ⨅ x : C, f x}

/-- A point of the restricted lower cylinder has its base in `C` and its height
at most the infimum on `C`. -/
theorem mem_restrictedLowerCylinder {f : E → EReal} {C : Set E} {p : E × ℝ} :
    p ∈ restrictedLowerCylinder f C ↔ p.1 ∈ C ∧ (p.2 : EReal) ≤ ⨅ x : C, f x :=
  Iff.rfl

/-- The height gap at displacement `z` is the infimum of the real height differences
between points of `A` and `B` whose base difference is exactly `z`. -/
noncomputable def heightGap [Sub E] [DecidableEq E]
    (A B : Set (E × ℝ)) (z : E) : EReal :=
  ⨅ p : A, ⨅ q : B,
    if p.1.1 - q.1.1 = z then ((p.1.2 - q.1.2 : ℝ) : EReal) else ⊤

/-- An admissible pair bounds the height gap from above at its base displacement. -/
theorem heightGap_le_of_pair [Sub E] [DecidableEq E]
    {A B : Set (E × ℝ)} {p q : E × ℝ} {z : E}
    (hp : p ∈ A) (hq : q ∈ B) (hz : p.1 - q.1 = z) :
    heightGap A B z ≤ ((p.2 - q.2 : ℝ) : EReal) := by
  unfold heightGap
  exact iInf_le_of_le ⟨p, hp⟩ (iInf_le_of_le ⟨q, hq⟩ (by simp [hz]))

/-- If the two sets have a common point and the heights of `A` lie above those of
`B` on every common base fiber, their height gap at zero displacement is zero. -/
theorem heightGap_zero_eq_zero [AddGroup E] [DecidableEq E]
    {A B : Set (E × ℝ)} {r : E × ℝ} (hrA : r ∈ A) (hrB : r ∈ B)
    (horder : ∀ p ∈ A, ∀ q ∈ B, p.1 = q.1 → q.2 ≤ p.2) :
    heightGap A B 0 = 0 := by
  apply le_antisymm
  · simpa using heightGap_le_of_pair hrA hrB (sub_self r.1)
  · unfold heightGap
    refine le_iInf fun p ↦ le_iInf fun q ↦ ?_
    by_cases hz : p.1.1 - q.1.1 = 0
    · rw [if_pos hz, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      exact sub_nonneg.mpr (horder p p.2 q q.2 (sub_eq_zero.mp hz))
    · simp [hz]

end Set

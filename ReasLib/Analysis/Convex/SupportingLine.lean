/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Deriv
import Mathlib.Topology.Semicontinuity.Lindelof

/-!
# Supporting lines of a real convex function

An interior supporting line is an affine minorant on the domain that touches the
graph at an interior point. The right derivative gives the slope of one such
line at each interior point. On the interior, the convex function is the
pointwise supremum of its supporting lines. When the interior is nonempty,
a sequence of supporting lines suffices.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 8.
-/

public section

namespace ConvexOn

/-- The right derivative of a convex function at an interior point gives a slope whose
line through the graph at that point minorizes the function on the whole domain. -/
private lemma rightDeriv_supports
    {I : Set ℝ} {φ : ℝ → ℝ} (hφ : ConvexOn ℝ I φ) {q : ℝ} (hq : q ∈ interior I) :
    ∀ x ∈ I, φ q + derivWithin φ (Set.Ioi q) q * (x - q) ≤ φ x :=
  (hφ.supportingSlope_iff (t := derivWithin φ (Set.Ioi q) q) hq).2
    ⟨hφ.leftDeriv_le_rightDeriv_of_mem_interior hq, le_rfl⟩

/-- The interior supporting lines of `φ` on `I` are affine minorants on all of `I` that touch
`φ` at an interior point, viewed as functions on the subtype `interior I`. Any real slope
satisfying this condition is allowed. -/
@[expose] def interiorSupportingLines (I : Set ℝ) (φ : ℝ → ℝ) :
    Set (interior I → ℝ) :=
  {g | ∃ q : interior I, ∃ a : ℝ,
      g = (fun y : interior I ↦ φ q + a * ((y : ℝ) - (q : ℝ))) ∧
        ∀ x ∈ I, φ q + a * (x - (q : ℝ)) ≤ φ x}

/-- For a convex function on `I`, the line with slope given by the right derivative at an
interior point belongs to the interior supporting-line family and touches the function there. -/
lemma rightDeriv_mem_interiorSupportingLines
    {I : Set ℝ} {φ : ℝ → ℝ} (hφ : ConvexOn ℝ I φ) (q : interior I) :
    let g : interior I → ℝ :=
      fun y ↦ φ q + derivWithin φ (Set.Ioi q) q * ((y : ℝ) - (q : ℝ))
    g ∈ interiorSupportingLines I φ ∧ g q = φ q := by
  let g : interior I → ℝ :=
    fun y ↦ φ q + derivWithin φ (Set.Ioi q) q * ((y : ℝ) - (q : ℝ))
  refine ⟨?_, ?_⟩
  · refine ⟨q, derivWithin φ (Set.Ioi q) q, rfl, ?_⟩
    intro x hx
    simpa using
      rightDeriv_supports hφ q.property x hx
  · simp

/-- Every restricted interior supporting line is lower semicontinuous on
the subtype `interior I`, because it is the restriction of an affine real map. -/
private lemma lowerSemicontinuous_of_mem_interiorSupportingLines {I : Set ℝ} {φ : ℝ → ℝ}
    {g : interior I → ℝ} (hg : g ∈ interiorSupportingLines I φ) :
    LowerSemicontinuous g := by
  rcases hg with ⟨q, a, rfl, -⟩
  -- Proof comment: once the affine witness is unpacked, continuity is immediate on the subtype.
  exact Continuous.lowerSemicontinuous <|
    continuous_const.add <|
      continuous_const.mul (continuous_subtype_val.sub continuous_const)

/-- The pointwise supremum of the interior supporting lines of a convex function on `I`
recovers the function on `interior I`. -/
lemma sSup_interiorSupportingLines {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ I φ) :
    sSup (interiorSupportingLines I φ) = Set.domRestrict (interior I) φ := by
  ext x
  rw [sSup_apply_eq_sSup_image]
  let g : interior I → ℝ :=
    fun y ↦ φ x + derivWithin φ (Set.Ioi x) x * ((y : ℝ) - x)
  have hg_contact : g ∈ interiorSupportingLines I φ ∧ g x = φ x := by
    simpa [g] using rightDeriv_mem_interiorSupportingLines hφ x
  have hEvalBdd : BddAbove (Function.eval x '' interiorSupportingLines I φ) := by
    refine ⟨φ x, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    rcases hf with ⟨q, a, rfl, hminor⟩
    exact hminor x (interior_subset x.property)
  apply le_antisymm
  · -- Proof comment: every member of the support family minorizes `φ`, so the pointwise supremum
    -- cannot exceed `φ`.
    exact csSup_le ⟨g x, ⟨g, hg_contact.1, rfl⟩⟩ fun z hz ↦ by
      rcases hz with ⟨f, hf, rfl⟩
      rcases hf with ⟨q, a, rfl, hminor⟩
      exact hminor x (interior_subset x.property)
  · -- Proof comment: the supporting line based at `x` touches `φ` exactly at `x`, forcing the
    -- pointwise supremum to reach `φ x`.
    exact hg_contact.2.symm.le.trans <|
      le_csSup hEvalBdd ⟨g, hg_contact.1, rfl⟩

/-- For a convex function on `I` with nonempty interior, a sequence of interior
supporting lines has pointwise supremum equal to the function on `interior I`. -/
lemma exists_seq_interiorSupportingLines {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ I φ) (hJ : Nonempty (interior I)) :
    ∃ g : ℕ → interior I → ℝ, (∀ n, g n ∈ interiorSupportingLines I φ) ∧
      (⨆ n, g n) = Set.domRestrict (interior I) φ := by
  classical
  let F : Set (interior I → ℝ) := interiorSupportingLines I φ
  have hF_nonempty : F.Nonempty := by
    rcases hJ with ⟨q⟩
    rcases rightDeriv_mem_interiorSupportingLines hφ q with ⟨hq, -⟩
    exact ⟨_, hq⟩
  have hF_bdd : BddAbove F := by
    refine ⟨Set.domRestrict (interior I) φ, ?_⟩
    intro f hf y
    rcases hf with ⟨q, a, rfl, hminor⟩
    exact hminor y (interior_subset y.property)
  have hIsLUB : IsLUB F (Set.domRestrict (interior I) φ) := by
    refine ⟨?_, ?_⟩
    · intro f hf y
      rcases hf with ⟨q, a, rfl, hminor⟩
      exact hminor y (interior_subset y.property)
    · intro u hu
      have hsSup_le : sSup F ≤ u := csSup_le hF_nonempty hu
      have hsSup_eq : sSup F = Set.domRestrict (interior I) φ := by
        simpa [F] using sSup_interiorSupportingLines hφ
      rwa [← hsSup_eq]
  obtain ⟨F', hF'sub, hF'count, hF'lub⟩ :=
    exists_countable_lowerSemicontinuous_isLUB
      (fun f hf ↦ lowerSemicontinuous_of_mem_interiorSupportingLines hf) hIsLUB
  rcases hF_nonempty with ⟨g₀, hg₀⟩
  let F'' : Set (interior I → ℝ) := insert g₀ F'
  have hF''count : F''.Countable := hF'count.insert g₀
  have hF''lub : IsLUB F'' (Set.domRestrict (interior I) φ) := by
    -- Proof comment: insert one known supporting line so that the enumerated family is visibly
    -- nonempty without changing the least upper bound.
    simpa [F'', sup_eq_right.2 (hIsLUB.1 hg₀)] using hF'lub.insert g₀
  have hF''nonempty : F''.Nonempty := ⟨g₀, by simp [F'']⟩
  obtain ⟨g, hg_range⟩ := hF''count.exists_eq_range hF''nonempty
  refine ⟨g, ?_, ?_⟩
  · intro n
    have hgn : g n ∈ F'' := by
      rw [hg_range]
      exact ⟨n, rfl⟩
    rcases hgn with rfl | hgn
    · exact hg₀
    · exact hF'sub hgn
  · have hsSup_eq : sSup F'' = Set.domRestrict (interior I) φ := hF''lub.csSup_eq hF''nonempty
    rw [hg_range, sSup_range] at hsSup_eq
    simpa using hsSup_eq

end ConvexOn

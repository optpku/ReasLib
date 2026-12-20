/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Qiming Dai, Zaiwen Wen
-/

public import ReasLib.Analysis.Convex.RecessionCone.Topology
import Mathlib.Topology.Order.Monotone

/-!
# Vertical sections of projected epigraphs

For a map `A` and an objective `h`, the projected epigraph records the
pairs `(A x, t)` with `h x ≤ t`. On a nonempty fiber of `A`,
the objective attains its minimum exactly when the vertical section is a
principal upper set.

For a real-valued objective, a closed convex projected epigraph with no
downward recession direction has vertical sections that are either empty
or closed upper half-lines.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 9.
-/

public section

/-- If `x0` minimizes `h` on the fiber `A x = y`, then the vertical section of `F`
is the principal upper set starting at `h x0`. -/
private lemma verticalSection_eq_principalUpperSet_of_minimizer
    {X Y H : Type*} [Preorder H] {A : X → Y} {h : X → H} {y : Y} {F : Set (Y × H)}
    (hF : F = {p | ∃ x, A x = p.1 ∧ h x ≤ p.2})
    {x0 : X} (hx0 : A x0 = y ∧ ∀ z, A z = y → h x0 ≤ h z) :
    (let verticalLine : Set (Y × H) := {p | p.1 = y}
     let principalUpperSet : H → Set (Y × H) := fun mu0 => {p | p.1 = y ∧ mu0 ≤ p.2}
     verticalLine ∩ F = principalUpperSet (h x0)) := by
  classical
  change ({p : Y × H | p.1 = y} ∩ F =
    {p : Y × H | p.1 = y ∧ h x0 ≤ p.2})
  ext p
  constructor
  · intro hp
    rcases hp with ⟨hp1, hpF⟩
    have hpF' : ∃ x, A x = p.1 ∧ h x ≤ p.2 := by
      simpa [hF] using hpF
    rcases hpF' with ⟨x, hxA, hxle⟩
    have hx0_le : h x0 ≤ h x := hx0.2 x (hxA.trans hp1)
    exact ⟨hp1, le_trans hx0_le hxle⟩
  · intro hp
    rcases hp with ⟨hp1, hp2⟩
    refine ⟨hp1, ?_⟩
    have hx0A : A x0 = p.1 := by simpa [hp1] using hx0.1
    have : ∃ x, A x = p.1 ∧ h x ≤ p.2 := ⟨x0, hx0A, hp2⟩
    simpa [hF] using this

/-- If the vertical section is a principal upper set, then `h` attains its infimum
on the fiber `A x = y`. -/
private lemma minimizer_of_verticalSection_eq_principalUpperSet
    {X Y H : Type*} [Preorder H] {A : X → Y} {h : X → H} {y : Y} {F : Set (Y × H)}
    (hF : F = {p | ∃ x, A x = p.1 ∧ h x ≤ p.2}) {mu0 : H}
    (hline :
      (let verticalLine : Set (Y × H) := {p | p.1 = y}
       let principalUpperSet : H → Set (Y × H) := fun mu0 => {p | p.1 = y ∧ mu0 ≤ p.2}
       verticalLine ∩ F = principalUpperSet mu0)) :
    ∃ x, A x = y ∧ ∀ z, A z = y → h x ≤ h z := by
  classical
  have hline' :
      ({p : Y × H | p.1 = y} ∩ F) =
        {p : Y × H | p.1 = y ∧ mu0 ≤ p.2} := by
    simpa using hline
  have hmem : (y, mu0) ∈ ({p : Y × H | p.1 = y} ∩ F) := by
    simp [hline']
  have hmemF : (y, mu0) ∈ F := hmem.2
  have hx : ∃ x, A x = y ∧ h x ≤ mu0 := by
    have : ∃ x, A x = (y, mu0).1 ∧ h x ≤ (y, mu0).2 := by
      simpa [hF] using hmemF
    simpa using this
  rcases hx with ⟨x0, hx0A, hx0le⟩
  refine ⟨x0, hx0A, ?_⟩
  intro z hzA
  have hzmemF : (y, h z) ∈ F := by
    have : ∃ x, A x = (y, h z).1 ∧ h x ≤ (y, h z).2 := by
      exact ⟨z, by simpa using hzA, le_rfl⟩
    simpa [hF] using this
  have hzmem : (y, h z) ∈ ({p : Y × H | p.1 = y} ∩ F) := by
    exact ⟨rfl, hzmemF⟩
  have hzmem' : (y, h z) ∈ {p : Y × H | p.1 = y ∧ mu0 ≤ p.2} := by
    simpa [hline'] using hzmem
  have hmu0_le : mu0 ≤ h z := hzmem'.2
  exact le_trans hx0le hmu0_le

/-- An inhabited fiber of `A` has a minimum for `h` exactly when its section in the
projected epigraph is a principal upper set. An empty section is impossible on such a fiber. -/
lemma fiber_minimum_iff_verticalSection_eq_principalUpperSet
    {X Y H : Type*} [Preorder H] (A : X → Y) (h : X → H) (y : Y) (F : Set (Y × H))
    (hF : F = {p | ∃ x, A x = p.1 ∧ h x ≤ p.2}) (hne : ∃ x, A x = y) :
    (∃ x, A x = y ∧ ∀ z, A z = y → h x ≤ h z) ↔
      (let verticalLine : Set (Y × H) := {p | p.1 = y}
       let principalUpperSet : H → Set (Y × H) :=
         fun mu0 => {p | p.1 = y ∧ mu0 ≤ p.2}
       (∃ mu0, verticalLine ∩ F = principalUpperSet mu0) ∨ verticalLine ∩ F = ∅) := by
  classical
  constructor
  · rintro ⟨x0, hx0A, hx0min⟩
    refine Or.inl ?_
    refine ⟨h x0, ?_⟩
    simpa using
      (verticalSection_eq_principalUpperSet_of_minimizer (A:=A) (h:=h) (y:=y) (F:=F)
        hF ⟨hx0A, hx0min⟩)
  · intro hsection
    rcases hsection with ⟨mu0, hline⟩ | hempty
    · exact minimizer_of_verticalSection_eq_principalUpperSet (A:=A) (h:=h) (y:=y) (F:=F) hF hline
    · exfalso
      rcases hne with ⟨x0, hx0A⟩
      have hx0memF : (y, h x0) ∈ F := by
        have : ∃ x, A x = (y, h x0).1 ∧ h x ≤ (y, h x0).2 := by
          exact ⟨x0, by simpa using hx0A, le_rfl⟩
        simpa [hF] using this
      have hx0mem : (y, h x0) ∈ ({p : Y × H | p.1 = y} ∩ F) := by
        exact ⟨rfl, hx0memF⟩
      have hempty' : ({p : Y × H | p.1 = y} ∩ F) = ∅ := by
        simpa using hempty
      simp [hempty'] at hx0mem

/-- Every vertical section of a closed convex projected epigraph with no downward
recession direction is empty or a closed upper half-line. -/
theorem verticalSection_eq_Ici_or_empty_of_isClosed_of_no_downward
    {X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X → Y) (h : X → ℝ) (y : Y) (F : Set (Y × ℝ))
    (hF : F = {p | ∃ x, A x = p.1 ∧ h x ≤ p.2})
    (hclosed : IsClosed F) (hconv : Convex ℝ F)
    (hdown : (0, -1) ∉ Set.rayRecessionCone ℝ F) :
    (let verticalLine : Set (Y × ℝ) := {p | p.1 = y}
     let closedHalfLine : ℝ → Set (Y × ℝ) := fun a => {p | p.1 = y ∧ a ≤ p.2}
     (∃ a, verticalLine ∩ F = closedHalfLine a) ∨ verticalLine ∩ F = ∅) := by
  let S : Set ℝ := {t | (y, t) ∈ F}
  have hSclosed : IsClosed S :=
    hclosed.preimage (continuous_const.prodMk continuous_id)
  have hSupper : ∀ ⦃a b : ℝ⦄, a ∈ S → a ≤ b → b ∈ S := by
    intro a b ha hab
    change (y, a) ∈ F at ha
    change (y, b) ∈ F
    rw [hF] at ha ⊢
    obtain ⟨x, hx, hxa⟩ := ha
    exact ⟨x, hx, hxa.trans hab⟩
  rcases S.eq_empty_or_nonempty with hSempty | hSne
  · right
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨z, t⟩ ⟨rfl, ht⟩
    have htS : t ∈ S := ht
    simp [hSempty] at htS
  · have hSb : BddBelow S := by
      by_contra hunbounded
      have hall (t : ℝ) : t ∈ S := by
        have hex : ∃ a ∈ S, ¬ t ≤ a := by
          by_contra h
          exact hunbounded ⟨t, fun a ha => not_not.mp (fun hta => h ⟨a, ha, hta⟩)⟩
        obtain ⟨a, ha, hta⟩ := hex
        exact hSupper ha (le_of_lt (lt_of_not_ge hta))
      exact hdown (halfline_mem_recessionCone
        ⟨(y, 0), hall 0⟩ hclosed hconv (x0 := (y, 0)) (y := (0, -1)) (by
          intro t _
          have ht : (y, -t) ∈ F := hall (-t)
          simpa using ht))
    have hleast := hSclosed.isLeast_csInf hSne hSb
    left
    refine ⟨sInf S, ?_⟩
    ext ⟨z, t⟩
    constructor
    · rintro ⟨rfl, ht⟩
      exact ⟨rfl, hleast.2 ht⟩
    · rintro ⟨rfl, ht⟩
      exact ⟨rfl, hSupper hleast.1 ht⟩

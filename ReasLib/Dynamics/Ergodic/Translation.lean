module

public import Mathlib.Dynamics.Ergodic.AddCircleAdd
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.NumberTheory.Real.Irrational
public import ReasLib.Data.ZMod.Coprime
public import ReasLib.Dynamics.Ergodic.InvariantEvent
public import ReasLib.GroupTheory.Coset.Translation
public import ReasLib.Probability.UniformOn

public section

open AddSubgroup ProbabilityTheory

namespace MeasureTheory

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableSingletonClass G]

/-- In a countable additive commutative group with measurable singletons, an event is invariant
under right translation by `r` exactly when it is a union of cosets of the subgroup generated
by `r`. -/
theorem isInvariantEvent_add_right_iff_eq_iUnion_translationCoset [Countable G]
    (r : G) (A : Set G) :
    IsInvariantEvent ((· + r) : G → G) A ↔
      ∃ s : Set G, A = ⋃ i ∈ s, translationCoset r i := by
  constructor
  · rintro ⟨_, hA⟩
    refine ⟨A, Set.ext fun x => ⟨?_, ?_⟩⟩
    · intro hx
      exact Set.mem_iUnion₂.2 ⟨x, hx, by simp [translationCoset]⟩
    · intro hx
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 hx
      obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 hxi
      have hx_eq : i + z • r = x := by rw [hz, add_comm i, sub_add_cancel]
      rw [← hx_eq]
      exact (mem_iff_add_zsmul_mem_of_preimage_eq r hA i z).mp hi
  · rintro ⟨s, rfl⟩
    refine ⟨(Set.to_countable _).measurableSet, Set.ext fun x => ?_⟩
    change x + r ∈ (⋃ i ∈ s, translationCoset r i) ↔ x ∈ (⋃ i ∈ s, translationCoset r i)
    have hr : r ∈ AddSubgroup.zmultiples r := AddSubgroup.mem_zmultiples r
    have hdiff (i : G) : x + r - i = (x - i) + r := by
      simp only [sub_eq_add_neg, add_right_comm x r (-i)]
    constructor
    · intro hx
      obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 hx
      change x + r - i ∈ AddSubgroup.zmultiples r at hx
      rw [hdiff] at hx
      apply Set.mem_iUnion₂.2
      refine ⟨i, hi, ?_⟩
      change x - i ∈ AddSubgroup.zmultiples r
      simpa using (AddSubgroup.zmultiples r).sub_mem hx hr
    · intro hx
      obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.1 hx
      apply Set.mem_iUnion₂.2
      refine ⟨i, hi, ?_⟩
      change x + r - i ∈ AddSubgroup.zmultiples r
      rw [hdiff]
      exact (AddSubgroup.zmultiples r).add_mem hx hr

/-- On a finite additive commutative group with measurable singletons, right translation
under the uniform probability measure is ergodic exactly when the translation element
generates the whole group. -/
theorem ergodic_add_right_uniformOn_univ_iff_zmultiples_eq_top [Fintype G] (r : G) :
    Ergodic ((· + r) : G → G) (uniformOn (Set.univ : Set G)) ↔
      AddSubgroup.zmultiples r = ⊤ := by
  constructor
  · intro hErg
    let H : Set G := AddSubgroup.zmultiples r
    have hH : IsInvariantEvent ((· + r) : G → G) H := by
      apply (isInvariantEvent_add_right_iff_eq_iUnion_translationCoset r H).2
      exact ⟨{0}, by simp [H, translationCoset]⟩
    have null_iff_empty (s : Set G) : uniformOn (Set.univ : Set G) s = 0 ↔ s = ∅ := by
      simpa only [Set.univ_inter] using
        (uniformOn_eq_zero_iff (t := s) (Set.finite_univ : (Set.univ : Set G).Finite))
    rcases hErg.toPreErgodic.measure_self_or_compl_eq_zero hH.1.nullMeasurableSet
      (Filter.EventuallyEq.of_eq hH.2) with hNull | hNull
    · have hZero : (0 : G) ∈ H := (AddSubgroup.zmultiples r).zero_mem
      rw [(null_iff_empty H).1 hNull] at hZero
      exact False.elim (Set.notMem_empty _ hZero)
    · have hUniv : H = Set.univ := Set.compl_empty_iff.mp ((null_iff_empty Hᶜ).1 hNull)
      exact (AddSubgroup.eq_top_iff' _).2 fun x => by
        change x ∈ H
        rw [hUniv]
        exact Set.mem_univ x
  · intro hTop
    refine Ergodic.of_preimage_eq (measurePreserving_add_right_uniformOn_univ r) ?_
    intro A hMeas hInv
    obtain ⟨s, hs⟩ :=
      (isInvariantEvent_add_right_iff_eq_iUnion_translationCoset r A).1 ⟨hMeas, hInv⟩
    have hCoset (i : G) : translationCoset r i = Set.univ := by
      ext x
      simp [translationCoset, hTop]
    rw [Filter.eventuallyEmptyOrUniv_iff']
    by_cases hNonempty : s.Nonempty
    · right
      obtain ⟨i, hi⟩ := hNonempty
      have hUniv : A = Set.univ := by
        rw [hs]
        apply Set.eq_univ_of_forall
        intro x
        exact Set.mem_iUnion₂.2 ⟨i, hi, by rw [hCoset]; exact Set.mem_univ x⟩
      exact Filter.EventuallyEq.of_eq hUniv
    · left
      apply Filter.EventuallyEq.of_eq
      simp [hs, Set.not_nonempty_iff_eq_empty.1 hNonempty]

end MeasureTheory

namespace ZMod

/-- For a nonzero modulus `n`, right translation by the residue of `r` on `ZMod n`
with the uniform probability measure is ergodic exactly when `r` and `n` are coprime. -/
theorem ergodic_add_right_iff_coprime (n r : ℕ) [NeZero n] :
    Ergodic ((· + (r : ZMod n)) : ZMod n → ZMod n)
      (uniformOn (Set.univ : Set (ZMod n))) ↔ Nat.Coprime r n :=
  (MeasureTheory.ergodic_add_right_uniformOn_univ_iff_zmultiples_eq_top (r : ZMod n)).trans
    (zmultiples_natCast_eq_top_iff_coprime n r)

end ZMod

/-- Right translation by the class of a real number `r` on the circle of period one is ergodic
for volume exactly when `r` is irrational. -/
theorem mod_one_rotation_ergodic_iff_irrational (r : ℝ) :
    Ergodic ((· + (r : AddCircle (1 : ℝ)))) MeasureTheory.volume ↔ Irrational r := by
  simpa only [addOrderOf_eq_zero_iff, AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div,
    div_one, Irrational, Set.mem_range] using
    (show Ergodic ((· + (r : AddCircle (1 : ℝ)))) ↔ addOrderOf (r : AddCircle (1 : ℝ)) = 0 from
      AddCircle.ergodic_add_right)

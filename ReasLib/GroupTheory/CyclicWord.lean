/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module
public import Mathlib.Data.List.Cycle
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Tactic

/-!
# Cyclic words and conjugacy in free groups

A cyclic word is a rotation class of cyclically reduced lists of signed
generators. These words encode the conjugacy classes of the free group
bijectively. The equivalence transports the action of free-group
automorphisms to cyclic words. The module also defines their length and
unsigned support, and the total length of a finite family.

## References

* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Chapter 1.
-/

public section

open scoped BigOperators
open List

universe u v

namespace Cycle

variable {X : Type u}

private theorem cyclicallyReduced_append_comm (A B : List (X × Bool)) :
    FreeGroup.IsCyclicallyReduced (A ++ B) ↔ FreeGroup.IsCyclicallyReduced (B ++ A) := by
  cases A with
  | nil => simp
  | cons a A =>
    cases B with
    | nil => simp
    | cons b B =>
      simp only [FreeGroup.isCyclicallyReduced_iff, FreeGroup.IsReduced, List.isChain_append,
        List.getLast?_append_cons]
      simp only [List.head?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.head?_cons,
        Option.mem_some_iff, forall_eq']
      tauto

/-- Cyclic reduction of a representative list is invariant under cyclic permutation. -/
theorem isCyclicallyReduced_iff_of_isRotated {L₁ L₂ : List (X × Bool)} (h : L₁ ~r L₂) :
    FreeGroup.IsCyclicallyReduced L₁ ↔ FreeGroup.IsCyclicallyReduced L₂ := by
  obtain ⟨n, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod]
  conv_lhs => rw [← List.take_append_drop (n % L₁.length) L₁]
  exact cyclicallyReduced_append_comm _ _

/-- A cyclically ordered word is reduced when one, equivalently every, representative list is a
cyclically reduced free-group word. -/
def IsCyclicallyReduced (w : Cycle (X × Bool)) : Prop :=
  Quotient.liftOn w FreeGroup.IsCyclicallyReduced fun _ _ h ↦
    propext (isCyclicallyReduced_iff_of_isRotated h)

/-- Reduction of a cyclic quotient representative computes by the free-group predicate. -/
@[simp] theorem isCyclicallyReduced_coe_iff {L : List (X × Bool)} :
    IsCyclicallyReduced (L : Cycle (X × Bool)) ↔ FreeGroup.IsCyclicallyReduced L :=
  Iff.rfl

/-- Cyclic permutation does not change the conjugacy class of the represented free-group word. -/
theorem conjClasses_mk_eq_of_isRotated {L₁ L₂ : List (X × Bool)} (h : L₁ ~r L₂) :
    ConjClasses.mk (FreeGroup.mk L₁) = ConjClasses.mk (FreeGroup.mk L₂) := by
  rw [List.isRotated_iff_mod] at h
  rcases h with ⟨n, -, rfl⟩
  let A : FreeGroup X := FreeGroup.mk (L₁.take (n % L₁.length))
  let B : FreeGroup X := FreeGroup.mk (L₁.drop (n % L₁.length))
  have hsplit : FreeGroup.mk L₁ = A * B := by
    dsimp [A, B]
    simpa only [FreeGroup.mul_mk] using
      congrArg FreeGroup.mk (List.take_append_drop (n % L₁.length) L₁).symm
  have hrotate : FreeGroup.mk (L₁.rotate n) = B * A := by
    have hrotateList : L₁.rotate n = L₁.drop (n % L₁.length) ++ L₁.take (n % L₁.length) :=
      List.rotate_eq_drop_append_take_mod
    dsimp [A, B]
    simpa [FreeGroup.mul_mk] using congrArg FreeGroup.mk hrotateList
  apply ConjClasses.mk_eq_mk_iff_isConj.2
  rw [isConj_iff]
  refine ⟨A⁻¹, ?_⟩
  calc
    A⁻¹ * FreeGroup.mk L₁ * (A⁻¹)⁻¹ = A⁻¹ * (A * B) * A := by rw [hsplit, inv_inv]
    _ = B * A := by group
    _ = FreeGroup.mk (L₁.rotate n) := hrotate.symm

end Cycle

/-- A cyclic word is a rotation class of signed letters equipped with cyclic reduction. -/
abbrev CyclicWord (X : Type u) :=
  { w : Cycle (X × Bool) // w.IsCyclicallyReduced }

namespace CyclicWord

variable {X : Type u}
variable {ι : Type v}

/-- The length of a cyclic word is the length of any representative list. -/
abbrev length (w : CyclicWord X) : ℕ := w.1.length

/-- The representative length of a cyclic word is definitionally the list length. -/
@[simp] theorem length_mk {L : List (X × Bool)} (hL : (L : Cycle (X × Bool)).IsCyclicallyReduced) :
    length ⟨(L : Cycle (X × Bool)), hL⟩ = L.length := rfl

/-- Forgetting signs yields the cyclic sequence of underlying letters. -/
abbrev letters (w : CyclicWord X) : Cycle X := w.1.map Prod.fst

/-- The unsigned support of a cyclic word. -/
abbrev support [DecidableEq X] (w : CyclicWord X) : Finset X := w.letters.toFinset

/-- A cyclic word has full support when every basis letter occurs, ignoring sign. -/
abbrev HasFullSupport (w : CyclicWord X) : Prop := ∀ x : X, x ∈ w.letters

/-- A reduced cyclic word determines the conjugacy class of the corresponding free-group element. -/
def toConjClasses (w : CyclicWord X) : ConjClasses (FreeGroup X) :=
  Quotient.liftOn w.1 (ConjClasses.mk ∘ FreeGroup.mk) fun _ _ h ↦
    Cycle.conjClasses_mk_eq_of_isRotated h

/-- The conjugacy-class bridge computes on every representative list. -/
@[simp] theorem toConjClasses_mk {L : List (X × Bool)}
    (hL : (L : Cycle (X × Bool)).IsCyclicallyReduced) :
    toConjClasses ⟨L, hL⟩ = ConjClasses.mk (FreeGroup.mk L) := by
  change (ConjClasses.mk (FreeGroup.mk L)) = ConjClasses.mk (FreeGroup.mk L)
  rfl

private def opposite (a : X × Bool) : X × Bool := (a.1, !a.2)

private theorem opposite_opposite (a : X × Bool) : opposite (opposite a) = a := by
  simp [opposite]

private theorem invRev_singleton (a : X × Bool) : FreeGroup.invRev [a] = [opposite a] :=
  rfl

private theorem not_adjacent_iff {a b : X × Bool} :
    ¬ (a.1 = b.1 → a.2 = b.2) ↔ opposite a = b := by
  obtain ⟨x, s⟩ := a
  obtain ⟨y, t⟩ := b
  cases s <;> cases t <;> simp [opposite]

private theorem reduced_mk_injective {A B : List (X × Bool)}
    (hA : FreeGroup.IsReduced A) (hB : FreeGroup.IsReduced B)
    (h : FreeGroup.mk A = FreeGroup.mk B) : A = B := by
  obtain ⟨C, hAC, hBC⟩ := FreeGroup.Red.exact.mp h
  exact (hA.red_iff_eq.mp hAC).symm.trans (hB.red_iff_eq.mp hBC)

private theorem rotated_of_reduced_conjugator (C : List (X × Bool))
    (hC : FreeGroup.IsReduced C) {A B : List (X × Bool)}
    (hA : FreeGroup.IsCyclicallyReduced A) (hB : FreeGroup.IsCyclicallyReduced B)
    (h : FreeGroup.mk (C ++ A ++ FreeGroup.invRev C) = FreeGroup.mk B) :
    A ~r B := by
  classical
  induction C using List.reverseRecOn generalizing A with
  | nil =>
    rw [reduced_mk_injective hA.1 hB.1 (by simpa using h)]
  | append_singleton C c ih =>
    have hC' : FreeGroup.IsReduced C := (List.isChain_append.mp hC).1
    rcases A with _ | ⟨a, A⟩
    · have hb : ([] : List (X × Bool)) = B := reduced_mk_injective
        FreeGroup.IsReduced.nil hB.1 (by
          simpa only [List.append_nil, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mul_inv_cancel,
            ← FreeGroup.one_eq_mk] using h)
      rw [hb]
    by_cases hfront : opposite c = a
    · have hr : a :: A ~r A ++ [a] := List.IsRotated.cons_append_singleton
      refine hr.trans (ih hC' ((Cycle.isCyclicallyReduced_iff_of_isRotated hr).mp hA) ?_)
      rw [FreeGroup.invRev_append, invRev_singleton, hfront] at h
      have ha : FreeGroup.mk [a] = (FreeGroup.mk [c])⁻¹ := by
        rw [FreeGroup.inv_mk, invRev_singleton, hfront]
      change FreeGroup.mk (C ++ [c] ++ ([a] ++ A) ++ ([a] ++ FreeGroup.invRev C)) =
        FreeGroup.mk B at h
      simpa only [← FreeGroup.mul_mk, ha, mul_assoc, mul_inv_cancel_left] using h
    by_cases hback : c ∈ (a :: A).getLast?
    · rcases List.eq_nil_or_concat' (a :: A) with hn | ⟨P, b, hP⟩
      · simp at hn
      have hbc : b = c := by simpa [hP] using hback
      subst b
      have hr : a :: A ~r c :: P := hP ▸ List.isRotated_concat c P
      refine hr.trans (ih hC' ((Cycle.isCyclicallyReduced_iff_of_isRotated hr).mp hA) ?_)
      rw [hP, FreeGroup.invRev_append] at h
      change FreeGroup.mk (C ++ ([c] ++ P) ++ FreeGroup.invRev C) = FreeGroup.mk B
      simpa only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mul_assoc,
        mul_inv_cancel_left] using h
    have hleft : FreeGroup.IsReduced ((C ++ [c]) ++ (a :: A)) :=
      List.isChain_append.mpr ⟨hC, hA.1, by
        have ha := not_not.mp ((not_congr not_adjacent_iff).mpr hfront)
        simpa using ha⟩
    have hright : FreeGroup.IsReduced ((a :: A) ++ FreeGroup.invRev (C ++ [c])) :=
      List.isChain_append.mpr ⟨hA.1, by
        change FreeGroup.IsReduced _
        rw [FreeGroup.isReduced_iff_not_step]
        intro D hD
        exact hC.not_step (by simpa only [FreeGroup.invRev_invRev] using hD.invRev),
        by
          rw [FreeGroup.invRev_append, invRev_singleton]
          intro d hd e he
          have he' : opposite c = e := by simpa using he
          subst e
          by_contra hn
          have hdc : d = c := by
            simpa only [opposite_opposite] using congrArg opposite (not_adjacent_iff.mp hn)
          exact hback (hdc ▸ hd)⟩
    have hwhole : FreeGroup.IsReduced ((C ++ [c]) ++ (a :: A) ++ FreeGroup.invRev (C ++ [c])) :=
      FreeGroup.IsReduced.append_overlap hleft hright (by simp)
    have hEq := reduced_mk_injective hwhole hB.1 h
    exfalso
    have hconj : ∃ d D, C ++ [c] = d :: D := by
      cases C <;> simp
    obtain ⟨d, D, hd⟩ := hconj
    rw [hd, FreeGroup.invRev_cons, invRev_singleton] at hEq
    have hb : FreeGroup.IsCyclicallyReduced
        (d :: (D ++ (a :: A) ++ FreeGroup.invRev D) ++ [opposite d]) := by
      simpa only [← hEq, List.cons_append, List.append_assoc] using hB
    have he := (FreeGroup.isCyclicallyReduced_cons_append_iff.mp hb).2
    cases d with
    | mk x b => cases b <;> simp [opposite] at he

/-- Reduced cyclic words are in one-to-one correspondence with free-group conjugacy classes. -/
theorem toConjClasses_bijective : Function.Bijective (toConjClasses : CyclicWord X →
    ConjClasses (FreeGroup X)) := by
  classical
  constructor
  · rintro ⟨q, hq⟩ ⟨r, hr⟩ h
    revert hq hr h
    refine Quotient.inductionOn₂ q r ?_
    intro A B hA hB h
    change ConjClasses.mk (FreeGroup.mk A) = ConjClasses.mk (FreeGroup.mk B) at h
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at h
    obtain ⟨c, hc⟩ := h
    apply Subtype.ext
    apply Cycle.coe_eq_coe.mpr
    apply rotated_of_reduced_conjugator c.toWord FreeGroup.isReduced_toWord
      (Cycle.isCyclicallyReduced_coe_iff.mp hA) (Cycle.isCyclicallyReduced_coe_iff.mp hB)
    simpa only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, FreeGroup.mk_toWord] using hc
  · intro q
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep q
    let L := g.toWord
    let R := FreeGroup.reduceCyclically L
    have hR : FreeGroup.IsCyclicallyReduced R :=
      FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord
    refine ⟨⟨R, Cycle.isCyclicallyReduced_coe_iff.mpr hR⟩, ?_⟩
    rw [toConjClasses_mk, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    refine ⟨FreeGroup.mk (FreeGroup.reduceCyclically.conjugator L), ?_⟩
    simpa only [← FreeGroup.inv_mk, ← FreeGroup.mul_mk, L, R, FreeGroup.mk_toWord] using
      congrArg FreeGroup.mk (FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically L)

/-- The canonical equivalence between reduced cyclic words and free-group conjugacy classes. -/
noncomputable def conjClassesEquiv : CyclicWord X ≃ ConjClasses (FreeGroup X) :=
  Equiv.ofBijective toConjClasses toConjClasses_bijective

/-- An automorphism of the free group acts on cyclic words via conjugacy classes. -/
noncomputable def map (α : MulAut (FreeGroup X)) : CyclicWord X → CyclicWord X :=
  conjClassesEquiv.symm ∘ ConjClasses.map α.toMonoidHom ∘ conjClassesEquiv

/-- The conjugacy-class map is natural for the transported automorphism action. -/
@[simp] theorem toConjClasses_map (α : MulAut (FreeGroup X)) (w : CyclicWord X) :
    toConjClasses (map α w) = ConjClasses.map α.toMonoidHom (toConjClasses w) := by
  change conjClassesEquiv (map α w) = ConjClasses.map α.toMonoidHom (conjClassesEquiv w)
  simp [map, conjClassesEquiv]

/-- The canonical action of free-group automorphisms on reduced cyclic words. -/
@[reducible] noncomputable instance : MulAction (MulAut (FreeGroup X)) (CyclicWord X) where
  smul α w := map α w
  one_smul w := by
    apply toConjClasses_bijective.1
    change toConjClasses (map 1 w) = toConjClasses w
    rw [toConjClasses_map]
    obtain ⟨a, ha⟩ := ConjClasses.exists_rep (toConjClasses w)
    rw [← ha]
    rfl
  mul_smul α β w := by
    apply toConjClasses_bijective.1
    change toConjClasses (map (α * β) w) = toConjClasses (map α (map β w))
    rw [toConjClasses_map, toConjClasses_map, toConjClasses_map]
    obtain ⟨a, ha⟩ := ConjClasses.exists_rep (toConjClasses w)
    rw [← ha]
    rfl

/-- The total cyclic length of a finite family of cyclic words. -/
def totalLength [Fintype ι] (w : ι → CyclicWord X) : ℕ := ∑ i, (w i).length

end CyclicWord

end

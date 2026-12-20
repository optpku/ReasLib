/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import ReasLib.GroupTheory.Dihedral
import Mathlib.GroupTheory.CoprodI

/-!
# Ping-pong for two subgroups

Suppose two subgroups act on a set with two disjoint nonempty subsets,
and every nonidentity element of either subgroup sends its own subset
into the other. If the two subgroups are not both of order two, their
canonical inclusions identify their join with their free product.
When both have order two, their join is dihedral with rotation
parameter given by the order of the product of the two involutions.
-/

public section

universe u v

open scoped Pointwise Monoid.Coprod
open Monoid.Coprod
open Cardinal

namespace Subgroup

variable {G : Type u} {Ω : Type v} [Group G] [MulAction G Ω]
variable (G₁ G₂ : Subgroup G)

/-- The canonical comparison map from the free product of two subgroups to their join. -/
private def coprodToSup : G₁ ∗ G₂ →* ↥(G₁ ⊔ G₂) :=
  lift (Subgroup.inclusion le_sup_left) (Subgroup.inclusion le_sup_right)

private theorem eq_top_of_contains_factors (K : Subgroup ↥(G₁ ⊔ G₂))
    (hleft : ∀ g : G₁, Subgroup.inclusion le_sup_left g ∈ K)
    (hright : ∀ g : G₂, Subgroup.inclusion le_sup_right g ∈ K) : K = ⊤ := by
  have hle : G₁ ⊔ G₂ ≤ K.map (G₁ ⊔ G₂).subtype :=
    sup_le (fun x hx => ⟨Subgroup.inclusion le_sup_left ⟨x, hx⟩, hleft ⟨x, hx⟩, rfl⟩)
      (fun x hx => ⟨Subgroup.inclusion le_sup_right ⟨x, hx⟩, hright ⟨x, hx⟩, rfl⟩)
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨y, hy, hxy⟩ := hle x.property
  exact (Subtype.ext hxy : y = x) ▸ hy

private theorem coprodToSup_surjective : Function.Surjective (coprodToSup G₁ G₂) := by
  apply MonoidHom.range_eq_top.mp
  apply eq_top_of_contains_factors
  · intro g
    exact ⟨inl g, lift_apply_inl _ _ _⟩
  · intro g
    exact ⟨inr g, lift_apply_inr _ _ _⟩

private abbrev pingPongFactor (i : Bool) : Subgroup G := if i then G₂ else G₁

private def toIndexedCoprod :
    G₁ ∗ G₂ →* Monoid.CoprodI (fun i => ↥(pingPongFactor G₁ G₂ i)) :=
  lift
    (Monoid.CoprodI.of (M := fun i => ↥(pingPongFactor G₁ G₂ i)) (i := false))
    (Monoid.CoprodI.of (M := fun i => ↥(pingPongFactor G₁ G₂ i)) (i := true))

private theorem toIndexedCoprod_injective : Function.Injective (toIndexedCoprod G₁ G₂) := by
  let factorMap (i : Bool) : ↥(pingPongFactor G₁ G₂ i) →* G₁ ∗ G₂ :=
    match i with
    | false => inl
    | true => inr
  let fromIndexed := Monoid.CoprodI.lift factorMap
  have h : fromIndexed.comp (toIndexedCoprod G₁ G₂) = MonoidHom.id _ := by
    apply Monoid.Coprod.hom_ext
    · ext g
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, toIndexedCoprod, lift_apply_inl]
      exact Monoid.CoprodI.lift_of (i := false) factorMap g
    · ext g
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, toIndexedCoprod, lift_apply_inr]
      exact Monoid.CoprodI.lift_of (i := true) factorMap g
  have hleft : Function.LeftInverse fromIndexed (toIndexedCoprod G₁ G₂) :=
    fun x => DFunLike.congr_fun h x
  exact hleft.injective

/-- The canonical comparison map to the join is bijective under the two-subgroup ping-pong
hypotheses when the two factors do not both have order two. -/
private theorem coprodToSup_bijective_of_pingPong
    (Ω₁ Ω₂ : Set Ω)
    (hdisjoint : Disjoint Ω₁ Ω₂)
    (hΩ₁ : Ω₁.Nonempty)
    (hΩ₂ : Ω₂.Nonempty)
    (h₁ : ∀ g : G₁, g ≠ 1 → (g : G) • Ω₁ ⊆ Ω₂)
    (h₂ : ∀ g : G₂, g ≠ 1 → (g : G) • Ω₂ ⊆ Ω₁)
    (hnot_dihedral : ¬ (Nat.card G₁ = 2 ∧ Nat.card G₂ = 2)) :
    Function.Bijective (coprodToSup G₁ G₂) := by
  refine ⟨?_, coprodToSup_surjective G₁ G₂⟩
  rcases subsingleton_or_nontrivial G₁ with hleft | hleft
  · have hproj : (inr : G₂ →* G₁ ∗ G₂).comp snd = MonoidHom.id _ := by
      apply Monoid.Coprod.hom_ext
      · ext g
        rw [hleft.elim g 1]
        simp
      · ext g
        simp
    have hmap : coprodToSup G₁ G₂ = (Subgroup.inclusion le_sup_right).comp snd := by
      apply Monoid.Coprod.hom_ext
      · ext g
        rw [hleft.elim g 1]
        simp
      · ext g
        simp [coprodToSup]
    rw [hmap]
    have hInv : Function.LeftInverse (inr : G₂ →* G₁ ∗ G₂) snd :=
      fun x => DFunLike.congr_fun hproj x
    exact (Subgroup.inclusion_injective le_sup_right).comp hInv.injective
  rcases subsingleton_or_nontrivial G₂ with hright | hright
  · have hproj : (inl : G₁ →* G₁ ∗ G₂).comp fst = MonoidHom.id _ := by
      apply Monoid.Coprod.hom_ext
      · ext g
        simp
      · ext g
        rw [hright.elim g 1]
        simp
    have hmap : coprodToSup G₁ G₂ = (Subgroup.inclusion le_sup_left).comp fst := by
      apply Monoid.Coprod.hom_ext
      · ext g
        simp [coprodToSup]
      · ext g
        rw [hright.elim g 1]
        simp
    rw [hmap]
    have hInv : Function.LeftInverse (inl : G₁ →* G₁ ∗ G₂) fst :=
      fun x => DFunLike.congr_fun hproj x
    exact (Subgroup.inclusion_injective le_sup_left).comp hInv.injective
  let F := pingPongFactor G₁ G₂
  have hcard : ∃ i, 3 ≤ #(F i) := by
    by_contra! h
    have card_two {α : Type u} (hn : Nontrivial α) (hlt : #α < 3) : Nat.card α = 2 := by
      have hl : 2 ≤ #α := Cardinal.two_le_iff_one_lt.mpr (Cardinal.one_lt_iff_nontrivial.mpr hn)
      have hu : #α ≤ 2 := (Cardinal.lt_natCast_add_one_iff (n := 2)).mp (by
        rw [← Nat.cast_add_one]
        exact hlt)
      exact congrArg Cardinal.toNat (le_antisymm hu hl) |>.trans (by norm_num)
    exact hnot_dihedral ⟨card_two hleft (h false), card_two hright (h true)⟩
  let X (i : Bool) := if i then Ω₁ else Ω₂
  have hX : ∀ i, (X i).Nonempty := by
    intro i
    cases i
    · exact hΩ₂
    · exact hΩ₁
  have hD : Pairwise (fun i j => Disjoint (X i) (X j)) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hdisjoint.symm
    · exact hdisjoint
    · exact (hij rfl).elim
  have hP : Pairwise (fun i j => ∀ g : F i, g ≠ 1 → (g : G) • X j ⊆ X i) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact h₁
    · exact h₂
    · exact (hij rfl).elim
  let f : Monoid.CoprodI (fun i => ↥(F i)) →* G :=
    Monoid.CoprodI.lift (fun i => (F i).subtype)
  have hf : Function.Injective f :=
    Monoid.CoprodI.lift_injective_of_ping_pong (fun i => (F i).subtype) (.inr hcard) X hX hD hP
  have hcomp : (G₁ ⊔ G₂).subtype.comp (coprodToSup G₁ G₂) =
      f.comp (toIndexedCoprod G₁ G₂) := by
    apply Monoid.Coprod.hom_ext
    · ext g
      simp only [MonoidHom.comp_apply, coprodToSup, toIndexedCoprod, lift_apply_inl]
      exact (Monoid.CoprodI.lift_of (i := false) (fun i => (F i).subtype) g).symm
    · ext g
      simp only [MonoidHom.comp_apply, coprodToSup, toIndexedCoprod, lift_apply_inr]
      exact (Monoid.CoprodI.lift_of (i := true) (fun i => (F i).subtype) g).symm
  intro x y hxy
  apply toIndexedCoprod_injective G₁ G₂
  apply hf
  exact DFunLike.congr_fun hcomp x |>.symm.trans
    ((congrArg (G₁ ⊔ G₂).subtype hxy).trans (DFunLike.congr_fun hcomp y))

variable
    (Ω₁ Ω₂ : Set Ω)
    (hdisjoint : Disjoint Ω₁ Ω₂)
    (hΩ₁ : Ω₁.Nonempty)
    (hΩ₂ : Ω₂.Nonempty)
    (h₁ : ∀ g : G₁, g ≠ 1 → (g : G) • Ω₁ ⊆ Ω₂)
    (h₂ : ∀ g : G₂, g ≠ 1 → (g : G) • Ω₂ ⊆ Ω₁)

/-- The canonical free-product equivalence to the join of two subgroups satisfying the
ping-pong hypotheses, away from the case where both factors have order two. -/
noncomputable def coprodSupEquivOfPingPong
    (hnot_dihedral : ¬ (Nat.card G₁ = 2 ∧ Nat.card G₂ = 2)) :
    G₁ ∗ G₂ ≃* ↥(G₁ ⊔ G₂) :=
  MulEquiv.ofBijective
    (coprodToSup G₁ G₂)
    (coprodToSup_bijective_of_pingPong
      G₁ G₂ Ω₁ Ω₂ hdisjoint hΩ₁ hΩ₂ h₁ h₂ hnot_dihedral)

/-- The ping-pong equivalence sends the left free-product factor to its inclusion in the join. -/
@[simp] theorem coprodSupEquivOfPingPong_inl
    (hnot_dihedral : ¬ (Nat.card G₁ = 2 ∧ Nat.card G₂ = 2)) (g : G₁) :
    coprodSupEquivOfPingPong G₁ G₂ Ω₁ Ω₂ hdisjoint hΩ₁ hΩ₂ h₁ h₂ hnot_dihedral
        (inl g) =
      Subgroup.inclusion le_sup_left g := by
  simp [coprodSupEquivOfPingPong, coprodToSup, MulEquiv.ofBijective_apply]

/-- The ping-pong equivalence sends the right free-product factor to its inclusion in the join. -/
@[simp] theorem coprodSupEquivOfPingPong_inr
    (hnot_dihedral : ¬ (Nat.card G₁ = 2 ∧ Nat.card G₂ = 2)) (g : G₂) :
    coprodSupEquivOfPingPong G₁ G₂ Ω₁ Ω₂ hdisjoint hΩ₁ hΩ₂ h₁ h₂ hnot_dihedral
        (inr g) =
      Subgroup.inclusion le_sup_right g := by
  simp [coprodSupEquivOfPingPong, coprodToSup, MulEquiv.ofBijective_apply]

private theorem exists_generator_of_card_two {H : Type*} [Group H] (h : Nat.card H = 2) :
    ∃ a : H, orderOf a = 2 ∧ ∀ x : H, x = 1 ∨ x = a := by
  obtain ⟨a, ha, huniq⟩ := (Nat.card_eq_two_iff' (1 : H)).mp h
  have hevery (x : H) : x = 1 ∨ x = a := by
    by_cases hx : x = 1
    · exact .inl hx
    · exact .inr (huniq x hx)
  have ha₂ : a ^ 2 = 1 := by
    rcases hevery (a ^ 2) with h | h
    · exact h
    · exact (ha (mul_left_cancel (show a * a = a * 1 by simpa [pow_two] using h))).elim
  exact ⟨a, orderOf_eq_prime_iff.mpr ⟨ha₂, ha⟩, hevery⟩

-- With a factor of cardinality at least three, the containment hypotheses let the
-- ping-pong argument detect nonidentity reduced alternating words. Trivial factors
-- are handled by projection. When both factors have order two, the product of the two
-- involutions is the rotation generator. Its order distinguishes the finite dihedral
-- cases from the infinite dihedral case, where that product has no positive power equal to one.
/-- If two subgroups acting on a type satisfy the alternating ping-pong hypotheses on disjoint
nonempty sets, their join is isomorphic to their free product, or both factors have order two and
their join is dihedral. -/
theorem coprod_or_dihedral_of_pingPong
    (Ω₁ Ω₂ : Set Ω) (hdisjoint : Disjoint Ω₁ Ω₂) (hΩ₁ : Ω₁.Nonempty) (hΩ₂ : Ω₂.Nonempty)
    (h₁ : ∀ g : G₁, g ≠ 1 → (g : G) • Ω₁ ⊆ Ω₂)
    (h₂ : ∀ g : G₂, g ≠ 1 → (g : G) • Ω₂ ⊆ Ω₁) :
    Nonempty (G₁ ∗ G₂ ≃* ↥(G₁ ⊔ G₂)) ∨
      Nat.card G₁ = 2 ∧ Nat.card G₂ = 2 ∧
        ∃ n : ℕ, Nonempty (DihedralGroup n ≃* ↥(G₁ ⊔ G₂)) := by
  by_cases h : Nat.card G₁ = 2 ∧ Nat.card G₂ = 2
  · obtain ⟨g₁, hg₁, hgen₁⟩ := exists_generator_of_card_two h.1
    obtain ⟨g₂, hg₂, hgen₂⟩ := exists_generator_of_card_two h.2
    let a : ↥(G₁ ⊔ G₂) := Subgroup.inclusion le_sup_left g₁
    let b : ↥(G₁ ⊔ G₂) := Subgroup.inclusion le_sup_right g₂
    have ha : orderOf a = 2 :=
      (orderOf_injective _ (Subgroup.inclusion_injective le_sup_left) g₁).trans hg₁
    have hb : orderOf b = 2 :=
      (orderOf_injective _ (Subgroup.inclusion_injective le_sup_right) g₂).trans hg₂
    have hgen : Subgroup.closure {a, b} = ⊤ := by
      apply eq_top_of_contains_factors
      · intro g
        rcases hgen₁ g with rfl | rfl
        · simpa only [map_one] using (Subgroup.closure ({a, b} : Set ↥(G₁ ⊔ G₂))).one_mem
        · exact Subgroup.subset_closure (Set.mem_insert a _)
      · intro g
        rcases hgen₂ g with rfl | rfl
        · simpa only [map_one] using (Subgroup.closure ({a, b} : Set ↥(G₁ ⊔ G₂))).one_mem
        · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton b))
    obtain ⟨e, _, _⟩ := DihedralGroup.exists_mulEquiv_of_involutions a b ha hb hgen
    exact .inr ⟨h.1, h.2, orderOf (a * b), ⟨e⟩⟩
  · exact .inl ⟨coprodSupEquivOfPingPong G₁ G₂ Ω₁ Ω₂ hdisjoint hΩ₁ hΩ₂ h₁ h₂ h⟩

end Subgroup

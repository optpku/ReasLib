/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.GroupTheory.HNNExtension
import Mathlib.GroupTheory.PushoutI
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Logic.Equiv.List

/-!
# Embedding countable groups into groups with prescribed conjugacy

Every countable group embeds in a countable group in the same universe
in which any two elements of equal order are conjugate. This also
applies to pairs of infinite-order elements.

For each equal-order pair, the construction uses an HNN extension to
conjugate its cyclic subgroups by a stable letter. An amalgamated
product combines these extensions over the original group. Iterating
this enlargement and taking the direct limit gives the desired group.
-/

namespace Group

open Monoid Subgroup

universe u

noncomputable section

private theorem powersKernel_eq {H : Type u} [Group H] {x y : H}
    (h : orderOf x = orderOf y) : (zpowersHom H x).ker = (zpowersHom H y).ker := by
  ext n
  change x ^ (Multiplicative.toAdd n) = 1 ↔ y ^ (Multiplicative.toAdd n) = 1
  rw [← orderOf_dvd_iff_zpow_eq_one, ← orderOf_dvd_iff_zpow_eq_one, h]

private def powersQuotientEquiv {H : Type u} [Group H] (z : H) :
    Multiplicative ℤ ⧸ (zpowersHom H z).ker ≃* zpowers z :=
  QuotientGroup.quotientKerEquivRange (zpowersHom H z)

private def powersEquiv {H : Type u} [Group H] {x y : H}
    (h : orderOf x = orderOf y) : zpowers x ≃* zpowers y :=
  (powersQuotientEquiv x).symm.trans <|
    (QuotientGroup.quotientMulEquivOfEq (powersKernel_eq h)).trans (powersQuotientEquiv y)

private theorem powersEquiv_generator {H : Type u} [Group H] {x y : H}
    (h : orderOf x = orderOf y) :
    powersEquiv h ⟨x, mem_zpowers x⟩ = ⟨y, mem_zpowers y⟩ := by
  let n : Multiplicative ℤ := Multiplicative.ofAdd 1
  have generator (z : H) :
      powersQuotientEquiv z (QuotientGroup.mk n) =
        (⟨z, mem_zpowers z⟩ : zpowers z) := by
    apply Subtype.ext
    change z ^ (1 : ℤ) = z
    exact zpow_one z
  unfold powersEquiv
  rw [← generator x, MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
    MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk, generator y]

private theorem countable_conQuotient {M : Type*} [Mul M] [Countable M] (c : Con M) :
    Countable c.Quotient := by
  unfold Con.Quotient
  infer_instance

private theorem countable_coprod (M N : Type*) [Monoid M] [Monoid N]
    [Countable M] [Countable N] : Countable (Coprod M N) :=
  @countable_conQuotient (FreeMonoid (M ⊕ N)) _
    (inferInstanceAs (Countable (List (M ⊕ N)))) (coprodCon M N)

private theorem countable_coprodI {ι : Type*} [Countable ι]
    (M : ι → Type*) [∀ i, Monoid (M i)] [∀ i, Countable (M i)] :
    Countable (CoprodI M) := by
  unfold CoprodI
  exact @countable_conQuotient (FreeMonoid (Σ i, M i)) _
    (inferInstanceAs (Countable (List (Σ i, M i)))) _

private theorem countable_hnn {H : Type u} [Group H] [Countable H]
    {A B : Subgroup H} (e : A ≃* B) : Countable (HNNExtension H A B e) :=
  @countable_conQuotient (Coprod H (Multiplicative ℤ)) _
    (@countable_coprod H (Multiplicative ℤ) _ _ _ (inferInstanceAs (Countable ℤ)))
    (HNNExtension.con H A B e)

private abbrev EqualOrderPair (H : Type u) [Group H] :=
  { p : H × H // orderOf p.1 = orderOf p.2 }

private abbrev PairExtension {H : Type u} [Group H] (p : EqualOrderPair H) :=
  HNNExtension H (zpowers p.1.1) (zpowers p.1.2) (powersEquiv p.2)

private def pairEmbedding {H : Type u} [Group H] (p : EqualOrderPair H) :
    H →* PairExtension p :=
  HNNExtension.of

private abbrev Enlargement (H : Type u) [Group H] :=
  PushoutI (pairEmbedding (H := H))

private theorem countable_enlargement (H : Type u) [Group H] [Countable H] :
    Countable (Enlargement H) :=
  @countable_conQuotient (Coprod (CoprodI (PairExtension (H := H))) H) _
    (@countable_coprod _ H _ _ (@countable_coprodI _ _ _ _ fun p =>
      countable_hnn (powersEquiv p.2)) _) (PushoutI.con (pairEmbedding (H := H)))

private def enlargementMap (H : Type u) [Group H] : H →* Enlargement H :=
  PushoutI.base pairEmbedding

private theorem enlargementMap_injective (H : Type u) [Group H] :
    Function.Injective (enlargementMap H) :=
  PushoutI.base_injective fun p => HNNExtension.of_injective (powersEquiv p.2)

private theorem enlargementMap_isConj {H : Type u} [Group H] {x y : H}
    (h : orderOf x = orderOf y) : IsConj (enlargementMap H x) (enlargementMap H y) := by
  let p : EqualOrderPair H := ⟨(x, y), h⟩
  have hconj : IsConj (pairEmbedding p x) (pairEmbedding p y) := by
    apply isConj_iff.mpr
    refine ⟨HNNExtension.t, ?_⟩
    have heq := HNNExtension.equiv_eq_conj (φ := powersEquiv h) ⟨x, mem_zpowers x⟩
    rw [powersEquiv_generator h] at heq
    exact heq.symm
  have himage := (PushoutI.of (φ := pairEmbedding (H := H)) p).map_isConj hconj
  rw [PushoutI.of_apply_eq_base, PushoutI.of_apply_eq_base] at himage
  exact himage

private def enlargementData (H : Type u) [Group H] : Σ T : Type u, Group T :=
  ⟨Enlargement H, inferInstance⟩

private def stageData (C : Type u) [Group C] : ℕ → (Σ T : Type u, Group T)
  | 0 => ⟨C, inferInstance⟩
  | n + 1 =>
    let prev := stageData C n
    @enlargementData prev.1 prev.2

private def Stage (C : Type u) [Group C] (n : ℕ) : Type u := (stageData C n).1

private instance stageGroup (C : Type u) [Group C] (n : ℕ) : Group (Stage C n) :=
  (stageData C n).2

private instance stageCountable (C : Type u) [Group C] [Countable C] (n : ℕ) :
    Countable (Stage C n) := by
  induction n with
  | zero => exact ‹Countable C›
  | succ n ih => exact @countable_enlargement (Stage C n) (stageGroup C n) ih

variable (C : Type u) [Group C]

private def stageMap (i j : ℕ) (h : i ≤ j) : Stage C i →* Stage C j :=
  Nat.leRecOn h (fun {k} f => (enlargementMap (Stage C k)).comp f) (MonoidHom.id _)

private theorem stageMap_self (i : ℕ) :
    stageMap C i i (Nat.le_refl i) = MonoidHom.id (Stage C i) :=
  Nat.leRecOn_self _

private theorem stageMap_succ (i j : ℕ) (h : i ≤ j) :
    stageMap C i (j + 1) (Nat.le_succ_of_le h) =
      (enlargementMap (Stage C j)).comp (stageMap C i j h) :=
  Nat.leRecOn_succ h _

private theorem stageMap_injective (i j : ℕ) (h : i ≤ j) :
    Function.Injective (stageMap C i j h) := by
  induction h with
  | refl =>
    rw [stageMap_self C i]
    exact Function.injective_id
  | step h ih =>
    rw [stageMap_succ C _ _ h]
    exact (enlargementMap_injective _).comp ih

private instance stageDirectedSystem :
    DirectedSystem (Stage C) (fun i j h => stageMap C i j h) where
  map_self {i} x := by rw [stageMap_self]; rfl
  map_map {k j i} hij hjk x := by
    induction hjk with
    | refl => rw [stageMap_self]; rfl
    | step hjk ih =>
      rw [stageMap_succ C j _ hjk, stageMap_succ C i _ (hij.trans hjk)]
      exact congrArg (enlargementMap (Stage C _)) ih

private abbrev Limit := DirectLimit (Stage C) (stageMap C)

private def limitInclusion (i : ℕ) : Stage C i →* Limit C where
  toFun x := ⟦⟨i, x⟩⟧
  map_one' := (DirectLimit.one_def i).symm
  map_mul' x y := (DirectLimit.mul_def i x y).symm

private theorem limitInclusion_injective (i : ℕ) : Function.Injective (limitInclusion C i) :=
  DirectLimit.mk_injective (stageMap C) (stageMap_injective C) i

private theorem limitInclusion_succ (i : ℕ) (x : Stage C i) :
    limitInclusion C (i + 1) (enlargementMap (Stage C i) x) = limitInclusion C i x := by
  have h := DirectLimit.mk_apply (f := stageMap C) i (i + 1) x (Nat.le_succ i)
  rw [stageMap_succ C i i (Nat.le_refl i)] at h
  rw [stageMap_self] at h
  exact h

/-- Every countable group embeds in a countable group in the same universe in which any two
elements of equal order are conjugate. This includes pairs of elements of infinite order,
whose `orderOf` is zero.

At each stage, stable letters conjugate the images of all equal-order pairs in a countable
overgroup. In the direct limit of the resulting countable chain of embeddings, every pair of
elements has representatives at a common stage, so an equal-order pair becomes conjugate at
the next stage. The inclusion of the initial stage gives the original embedding. -/
public theorem exists_countable_overgroup_isConj_of_orderOf_eq [Countable C] :
    ∃ (G : Type u) (_ : Group G) (_ : Countable G) (f : C →* G),
      Function.Injective f ∧ ∀ x y : G, orderOf x = orderOf y → IsConj x y := by
  refine ⟨Limit C, inferInstance, inferInstance, limitInclusion C 0,
    limitInclusion_injective C 0, ?_⟩
  intro x y h
  obtain ⟨i, a, b, rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ (stageMap C) x y
  change orderOf (limitInclusion C i a) = orderOf (limitInclusion C i b) at h
  rw [orderOf_injective _ (limitInclusion_injective C i),
    orderOf_injective _ (limitInclusion_injective C i)] at h
  change IsConj (limitInclusion C i a) (limitInclusion C i b)
  simpa only [limitInclusion_succ] using
    (limitInclusion C (i + 1)).map_isConj (enlargementMap_isConj (H := Stage C i) h)

end

end Group

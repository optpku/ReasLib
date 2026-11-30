module

public import Mathlib.GroupTheory.Divisible
public import Mathlib.GroupTheory.Rank
public import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.HNNExtension
import Mathlib.GroupTheory.PushoutI
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Logic.Equiv.List
import Mathlib.Order.Zorn
import ReasLib.GroupTheory.Coprod.TwoFactorFamily
import ReasLib.GroupTheory.TwoGenerator

universe u

namespace Group

open Function Subgroup Monoid
open Monoid.CoprodI

private abbrev CountableGroup := Σ G : Type u, { _g : Group G // Countable G }

private def carrier (P : CountableGroup.{u}) := P.1

private instance (P : CountableGroup.{u}) : Group (carrier P) := P.2.1

private instance (P : CountableGroup.{u}) : Countable (carrier P) := P.2.2

private def pack (G : Type u) [Group G] [Countable G] : CountableGroup.{u} :=
  ⟨G, inferInstance, inferInstance⟩

private abbrev Embedding (P Q : CountableGroup.{u}) :=
  { f : carrier P →* carrier Q // Injective f }

private def chainMap (S : ℕ → CountableGroup.{u})
    (step : ∀ i, Embedding (S i) (S (i + 1))) (i j : ℕ) (h : i ≤ j) :
    Embedding (S i) (S j) :=
  Nat.leRecOn (C := fun j => Embedding (S i) (S j)) h
    (fun {k} f => ⟨(step k).1.comp f.1, (step k).2.comp f.2⟩)
    ⟨MonoidHom.id _, injective_id⟩

private def transition (S : ℕ → CountableGroup.{u})
    (step : ∀ i, Embedding (S i) (S (i + 1))) (i j : ℕ) (h : i ≤ j) :
    carrier (S i) →* carrier (S j) :=
  (chainMap S step i j h).1

private instance (S : ℕ → CountableGroup.{u}) (step : ∀ i, Embedding (S i) (S (i + 1))) :
    DirectedSystem (fun i => carrier (S i)) (fun i j h => transition S step i j h) where
  map_self x := by simp [transition, chainMap, Nat.leRecOn_self]
  map_map {k j i} hij hjk x := by
    induction k, hjk using Nat.le_induction with
    | base => simp [transition, chainMap, Nat.leRecOn_self]
    | succ k hjk ih =>
      simpa only [transition, chainMap, Nat.leRecOn_succ hjk,
        Nat.leRecOn_succ (hij.trans hjk), MonoidHom.comp_apply] using
        congrArg (fun y => (step k).1 y) ih

private noncomputable def chainLimit (S : ℕ → CountableGroup.{u})
    (step : ∀ i, Embedding (S i) (S (i + 1))) : CountableGroup.{u} :=
  pack (DirectLimit (fun i => carrier (S i)) (transition S step))

private noncomputable def intoLimit (S : ℕ → CountableGroup.{u})
    (step : ∀ i, Embedding (S i) (S (i + 1))) (i : ℕ) :
    Embedding (S i) (chainLimit S step) :=
  ⟨{ toFun := fun x => ⟦⟨i, x⟩⟧
     map_one' := (DirectLimit.one_def (f := transition S step) i).symm
     map_mul' := fun x y => (DirectLimit.mul_def (f := transition S step) i x y).symm },
    DirectLimit.mk_injective (transition S step) (fun i j h => (chainMap S step i j h).2) i⟩

private theorem intoLimit_transition (S : ℕ → CountableGroup.{u})
    (step : ∀ i, Embedding (S i) (S (i + 1))) {i j : ℕ} (h : i ≤ j) (x : carrier (S i)) :
    (intoLimit S step j).1 (transition S step i j h x) = (intoLimit S step i).1 x :=
  show (⟦⟨j, transition S step i j h x⟩⟧ : DirectLimit _ (transition S step)) = ⟦⟨i, x⟩⟧ from
    DirectLimit.mk_apply (f := transition S step) i j x h

private theorem cyclicKernels_eq {G : Type u} [Group G] {x y : G}
    (h : orderOf x = orderOf y) : (zpowersHom G x).ker = (zpowersHom G y).ker := by
  rw [zpowersHom_ker_eq, zpowersHom_ker_eq, h]

private noncomputable def cyclicEquiv {G : Type u} [Group G] {x y : G}
    (h : orderOf x = orderOf y) : zpowers x ≃* zpowers y :=
  (QuotientGroup.quotientKerEquivRange (zpowersHom G x)).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq (cyclicKernels_eq h)).trans
      (QuotientGroup.quotientKerEquivRange (zpowersHom G y)))

private theorem cyclicEquiv_generator {G : Type u} [Group G] {x y : G}
    (h : orderOf x = orderOf y) :
    (cyclicEquiv h ⟨x, mem_zpowers x⟩ : G) = y := by
  let z := Multiplicative.ofAdd (1 : ℤ)
  have generator (a : G) :
      (QuotientGroup.quotientKerEquivRange (zpowersHom G a) (QuotientGroup.mk z) : G) = a :=
    zpow_one a
  have hx : (QuotientGroup.quotientKerEquivRange (zpowersHom G x)).symm
      ⟨x, mem_zpowers x⟩ = QuotientGroup.mk z :=
    (MulEquiv.symm_apply_eq _).2 (Subtype.ext (generator x).symm)
  change (QuotientGroup.quotientKerEquivRange (zpowersHom G y)
    (QuotientGroup.quotientMulEquivOfEq (cyclicKernels_eq h)
      ((QuotientGroup.quotientKerEquivRange (zpowersHom G x)).symm
        ⟨x, mem_zpowers x⟩)) : G) = y
  rw [hx, QuotientGroup.quotientMulEquivOfEq_mk]
  exact generator y

private theorem freeMonoidCountable (X : Type*) [Countable X] : Countable (FreeMonoid X) :=
  Countable.of_equiv (List X) FreeMonoid.ofList

private theorem hnnCountable {G : Type u} [Group G] [Countable G]
    {A B : Subgroup G} (e : A ≃* B) : Countable (HNNExtension G A B e) := by
  have hsum : Countable (G ⊕ Multiplicative ℤ) :=
    Countable.of_equiv (G ⊕ ℤ) (Equiv.refl (G ⊕ ℤ))
  have h := @Function.Surjective.countable _ _
    (@freeMonoidCountable (G ⊕ Multiplicative ℤ) hsum)
    _ (Monoid.Coprod.mk_surjective (M := G) (N := Multiplicative ℤ))
  exact @Function.Surjective.countable _ _ h _
    (Con.mk'_surjective (c := HNNExtension.con G A B e))

private noncomputable def adjoinTarget {G : Type u} [Group G] (x y : G) : G :=
  if orderOf x = orderOf y then y else x

private theorem adjoinTarget_order {G : Type u} [Group G] (x y : G) :
    orderOf x = orderOf (adjoinTarget x y) := by
  unfold adjoinTarget
  split
  · assumption
  · rfl

private noncomputable def adjoin (P : CountableGroup.{u}) (x y : carrier P) :
    Σ Q, Embedding P Q :=
  let e := cyclicEquiv (adjoinTarget_order x y)
  ⟨@pack (HNNExtension (carrier P) (zpowers x) (zpowers (adjoinTarget x y)) e) _
    (hnnCountable e), HNNExtension.of (φ := e), HNNExtension.of_injective e⟩

private theorem adjoin_conj (P : CountableGroup.{u}) {x y : carrier P}
    (h : orderOf x = orderOf y) :
    IsConj ((adjoin P x y).2.1 x) ((adjoin P x y).2.1 y) := by
  let e := cyclicEquiv (adjoinTarget_order x y)
  change IsConj (HNNExtension.of (φ := e) x) (HNNExtension.of (φ := e) y)
  refine isConj_iff.mpr ⟨HNNExtension.t (φ := e), ?_⟩
  rw [← HNNExtension.equiv_eq_conj (φ := e) ⟨x, mem_zpowers x⟩]
  exact congrArg (HNNExtension.of (φ := e))
    ((cyclicEquiv_generator (adjoinTarget_order x y)).trans (ite_eq_left h))

private noncomputable def pairAt (P : CountableGroup.{u}) : ℕ → carrier P × carrier P :=
  (exists_surjective_nat (carrier P × carrier P)).choose

private theorem pairAt_surjective (P : CountableGroup.{u}) : Surjective (pairAt P) :=
  (exists_surjective_nat (carrier P × carrier P)).choose_spec

private noncomputable def pairExtension (P : CountableGroup.{u}) :
    ℕ → Σ Q, Embedding P Q
  | 0 => ⟨P, MonoidHom.id _, injective_id⟩
  | n + 1 =>
    let prev := pairExtension P n
    let pair := pairAt P n
    let next := adjoin prev.1 (prev.2.1 pair.1) (prev.2.1 pair.2)
    ⟨next.1, next.2.1.comp prev.2.1, next.2.2.comp prev.2.2⟩

private noncomputable def pairStep (P : CountableGroup.{u}) (n : ℕ) :
    Embedding (pairExtension P n).1 (pairExtension P (n + 1)).1 :=
  let prev := pairExtension P n
  let pair := pairAt P n
  (adjoin prev.1 (prev.2.1 pair.1) (prev.2.1 pair.2)).2

private theorem pairExtension_comp (P : CountableGroup.{u}) (n : ℕ) :
    (pairExtension P n).2.1 =
      transition (fun k => (pairExtension P k).1) (pairStep P) 0 n (Nat.zero_le n) := by
  induction n with
  | zero => simp only [transition, chainMap, Nat.leRecOn_self]; rfl
  | succ n ih =>
    change (pairStep P n).1.comp (pairExtension P n).2.1 = _
    rw [ih]
    simp only [transition, chainMap, Nat.leRecOn_succ (Nat.zero_le n)]
    rfl

private noncomputable def enlarge (P : CountableGroup.{u}) : Σ Q, Embedding P Q :=
  ⟨chainLimit (fun n => (pairExtension P n).1) (pairStep P),
    intoLimit (fun n => (pairExtension P n).1) (pairStep P) 0⟩

private theorem enlarge_conj (P : CountableGroup.{u}) {x y : carrier P}
    (h : orderOf x = orderOf y) :
    IsConj ((enlarge P).2.1 x) ((enlarge P).2.1 y) := by
  obtain ⟨n, hn⟩ := pairAt_surjective P (x, y)
  let f := (pairExtension P n).2
  let pair := pairAt P n
  have hx : pair.1 = x := congrArg Prod.fst hn
  have hy : pair.2 = y := congrArg Prod.snd hn
  have hord : orderOf (f.1 pair.1) = orderOf (f.1 pair.2) := by
    rwa [orderOf_injective _ f.2, orderOf_injective _ f.2, hx, hy]
  have hc := adjoin_conj (pairExtension P n).1 hord
  change IsConj ((pairExtension P (n + 1)).2.1 pair.1)
    ((pairExtension P (n + 1)).2.1 pair.2) at hc
  rw [hx, hy] at hc
  have he (a : carrier P) :
      (intoLimit (fun k => (pairExtension P k).1) (pairStep P) (n + 1)).1
        ((pairExtension P (n + 1)).2.1 a) = (enlarge P).2.1 a := by
    rw [pairExtension_comp]
    exact intoLimit_transition (fun k => (pairExtension P k).1) (pairStep P) (Nat.zero_le _) a
  have hm := (intoLimit (fun k => (pairExtension P k).1) (pairStep P) (n + 1)).1.map_isConj hc
  change IsConj
    ((intoLimit (fun k => (pairExtension P k).1) (pairStep P) (n + 1)).1
      ((pairExtension P (n + 1)).2.1 x))
    ((intoLimit (fun k => (pairExtension P k).1) (pairStep P) (n + 1)).1
      ((pairExtension P (n + 1)).2.1 y)) at hm
  rwa [he, he] at hm

private noncomputable def stages (P : CountableGroup.{u}) : ℕ → CountableGroup.{u}
  | 0 => P
  | n + 1 => (enlarge (stages P n)).1

private noncomputable def stageStep (P : CountableGroup.{u}) (n : ℕ) :
    Embedding (stages P n) (stages P (n + 1)) :=
  (enlarge (stages P n)).2

private noncomputable def completion (P : CountableGroup.{u}) :=
  chainLimit (stages P) (stageStep P)

private theorem completion_conj (P : CountableGroup.{u}) {x y : carrier (completion P)}
    (h : orderOf x = orderOf y) : IsConj x y := by
  obtain ⟨n, a, b, rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ (transition (stages P) (stageStep P)) x y
  let f := intoLimit (stages P) (stageStep P) n
  change orderOf (f.1 a) = orderOf (f.1 b) at h
  rw [orderOf_injective _ f.2, orderOf_injective _ f.2] at h
  have hc := enlarge_conj (stages P n) h
  have he (z : carrier (stages P n)) :
      (intoLimit (stages P) (stageStep P) (n + 1)).1 ((stageStep P n).1 z) = f.1 z := by
    have ht := intoLimit_transition (stages P) (stageStep P) (Nat.le_succ n) z
    simpa only [transition, chainMap, Nat.leRecOn_succ', MonoidHom.comp_apply,
      MonoidHom.id_apply] using ht
  have hm := (intoLimit (stages P) (stageStep P) (n + 1)).1.map_isConj hc
  change IsConj
    ((intoLimit (stages P) (stageStep P) (n + 1)).1 ((stageStep P n).1 a))
    ((intoLimit (stages P) (stageStep P) (n + 1)).1 ((stageStep P n).1 b)) at hm
  rw [he, he] at hm
  exact hm

private theorem freeProduct_orderOf_mul {ι : Type} {M : ι → Type u} [∀ i, Group (M i)]
    {i j : ι} (hij : i ≠ j) {a : M i} {b : M j} (ha : a ≠ 1) (hb : b ≠ 1) :
    orderOf (of a * of b : CoprodI M) = 0 := by
  classical
  let w := NeWord.append (NeWord.singleton a ha) hij (NeWord.singleton b hb)
  let words : ℕ → NeWord M i j :=
    Nat.rec w (fun _ prev => NeWord.append prev hij.symm w)
  have hw (n : ℕ) : (words n).prod = (of a * of b : CoprodI M) ^ (n + 1) := by
    induction n with
    | zero => simp [words, w]
    | succ n ih =>
      change (NeWord.append (words n) hij.symm w).prod = _
      rw [NeWord.append_prod, ih, pow_succ _ (n + 1)]
      simp [w]
  rw [orderOf_eq_zero_iff, isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, he⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have he' : (words n).prod = 1 := (hw n).trans he
  change (words n).toWord.prod = 1 at he'
  have hEq : (words n).toWord = Word.empty :=
    (Word.equiv (M := M)).symm.injective (he'.trans Word.prod_empty.symm)
  exact (words n).toList_ne_nil (congrArg Word.toList hEq)

private def seedFactor (C : Type u) : Option (Bool × ℕ) → Type u
  | none => C
  | some (_, n) => ULift (Multiplicative (ZMod n))

private instance (C : Type u) [Group C] (i : Option (Bool × ℕ)) : Group (seedFactor C i) := by
  cases i with
  | none => exact ‹Group C›
  | some p => exact inferInstanceAs (Group (ULift (Multiplicative (ZMod p.2))))

private instance (C : Type u) [Countable C] (i : Option (Bool × ℕ)) :
    Countable (seedFactor C i) := by
  cases i with
  | none => exact ‹Countable C›
  | some p =>
    rcases p with ⟨_, n⟩
    cases n with
    | zero => exact Countable.of_equiv ℤ Equiv.ulift.symm
    | succ n => exact Countable.of_equiv (Fin (n + 1)) Equiv.ulift.symm

private theorem seedCountable (C : Type u) [Group C] [Countable C] :
    Countable (CoprodI (seedFactor C)) :=
  @Function.Surjective.countable _ _ (freeMonoidCountable (Σ i, seedFactor C i)) _
    (Con.mk'_surjective (c := _))

private def seedGenerator (C : Type u) [Group C] (b : Bool) (n : ℕ) :
    CoprodI (seedFactor C) :=
  of (M := seedFactor C) (i := some (b, n)) (ULift.up (Multiplicative.ofAdd (1 : ZMod n)))

private theorem seedGenerator_order (C : Type u) [Group C] (b : Bool) (n : ℕ) :
    orderOf (seedGenerator C b n) = n := by
  let x : seedFactor C (some (b, n)) := ULift.up (Multiplicative.ofAdd (1 : ZMod n))
  calc
    orderOf (seedGenerator C b n) = orderOf x :=
      orderOf_injective (of (M := seedFactor C) (i := some (b, n)))
        (of_injective (M := seedFactor C) (some (b, n))) x
    _ = n := by
      change orderOf (ULift.up (Multiplicative.ofAdd (1 : ZMod n))) = n
      rw [← MulEquiv.orderOf_eq MulEquiv.ulift]
      exact ZMod.addOrderOf_one n

private theorem seed_pair (C : Type u) [Group C] (n : ℕ) (hn : n ≠ 1) :
    orderOf (seedGenerator C false n * seedGenerator C true n) = 0 := by
  unfold seedGenerator
  apply freeProduct_orderOf_mul (by simp : some (false, n) ≠ some (true, n))
  · intro h
    have he : seedGenerator C false n = 1 := by
      unfold seedGenerator
      rw [h, map_one]
    exact hn ((seedGenerator_order C false n).symm.trans (he ▸ orderOf_one))
  · intro h
    have he : seedGenerator C true n = 1 := by
      unfold seedGenerator
      rw [h, map_one]
    exact hn ((seedGenerator_order C true n).symm.trans (he ▸ orderOf_one))

private theorem seed_decomposition (C : Type u) [Group C] (n : ℕ) (hn : n ≠ 1) :
    orderOf ((seedGenerator C false 0)⁻¹ * seedGenerator C true n) = 0 := by
  let x : seedFactor C (some (false, 0)) := ULift.up (Multiplicative.ofAdd (1 : ZMod 0))
  let y : seedFactor C (some (true, n)) := ULift.up (Multiplicative.ofAdd (1 : ZMod n))
  change orderOf ((of (M := seedFactor C) (i := some (false, 0)) x)⁻¹ *
    of (M := seedFactor C) (i := some (true, n)) y) = 0
  rw [← map_inv (of (M := seedFactor C) (i := some (false, 0))) x]
  apply freeProduct_orderOf_mul (by simp : some (false, 0) ≠ some (true, n))
  · intro h
    have he : (seedGenerator C false 0)⁻¹ = 1 := by
      change (of (M := seedFactor C) (i := some (false, 0)) x)⁻¹ = 1
      rw [← map_inv (of (M := seedFactor C) (i := some (false, 0))) x, h, map_one]
    have ho := seedGenerator_order C false 0
    rw [← orderOf_inv, he, orderOf_one] at ho
    exact Nat.one_ne_zero ho
  · intro h
    have he : seedGenerator C true n = 1 := by
      change of (M := seedFactor C) (i := some (true, n)) y = 1
      rw [h, map_one]
    exact hn ((seedGenerator_order C true n).symm.trans (he ▸ orderOf_one))

private theorem simpleOfConjugacy {G : Type u} [Group G]
    (conj : ∀ {x y : G}, orderOf x = orderOf y → IsConj x y)
    (t : G) (ht : orderOf t = 0) (a b : ℕ → G)
    (ha : ∀ n, orderOf (a n) = n) (hb : ∀ n, orderOf (b n) = n)
    (hab : ∀ n ≠ 1, orderOf (a n * b n) = 0)
    (htb : ∀ n ≠ 1, orderOf (t⁻¹ * b n) = 0) : IsSimpleGroup G := by
  refine { toNontrivial := ⟨⟨t, 1, ?_⟩⟩, eq_bot_or_eq_top_of_normal := ?_ }
  · intro he
    rw [he, orderOf_one] at ht
    exact Nat.one_ne_zero ht
  intro N normal
  by_cases hN : N = ⊥
  · exact Or.inl hN
  right
  have transfer {x y : G} (hx : x ∈ N) (he : orderOf x = orderOf y) : y ∈ N := by
    obtain ⟨s, hs⟩ := isConj_iff.mp (conj he)
    exact hs ▸ normal.conj_mem x hx s
  rw [eq_bot_iff_forall] at hN
  push Not at hN
  obtain ⟨x, hx, hx'⟩ := hN
  have ho : orderOf x ≠ 1 := fun h => hx' (orderOf_eq_one_iff.mp h)
  obtain ⟨y, hy, hy'⟩ : ∃ y ∈ N, orderOf y = 0 := by
    refine ⟨a (orderOf x) * b (orderOf x), N.mul_mem ?_ ?_, hab _ ho⟩
    · exact transfer hx (ha _).symm
    · exact transfer hx (hb _).symm
  apply top_unique
  intro z _
  by_cases hz : z = 1
  · exact hz ▸ N.one_mem
  have hm : orderOf z ≠ 1 := fun h => hz (orderOf_eq_one_iff.mp h)
  have hprod := N.mul_mem (transfer hy (hy'.trans ht.symm))
    (transfer hy (hy'.trans (htb _ hm).symm))
  rw [← mul_assoc, mul_inv_cancel, one_mul] at hprod
  exact transfer hprod (hb _)

private theorem powerSurjectiveOfConjugacy {G : Type u} [Group G]
    (conj : ∀ {x y : G}, orderOf x = orderOf y → IsConj x y)
    (a : ℕ → G) (ha : ∀ m, orderOf (a m) = m) {n : ℕ} (hn : n ≠ 0) :
    Surjective (fun z : G => z ^ n) := by
  intro x
  let y := a (orderOf x * n)
  have hy : orderOf y = orderOf x * n := ha _
  have he : orderOf (y ^ n) = orderOf x := by
    rw [orderOf_pow_of_dvd hn (hy.symm ▸ dvd_mul_left n (orderOf x)), hy, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hn)]
  obtain ⟨s, hs⟩ := isConj_iff.mp (conj he)
  refine ⟨s * y * s⁻¹, ?_⟩
  change (s * y * s⁻¹) ^ n = x
  rwa [conj_pow]

/-- Every countable group embeds in a countable simple group in the same universe in which
every element has a root of each positive integer order. -/
public theorem exists_countable_simple_divisible_embedding (C : Type u) [Group C] [Countable C] :
    ∃ (G : Type u) (_ : Group G) (f : C →* G) (_ : RootableBy G ℕ),
      Countable G ∧ IsSimpleGroup G ∧ Function.Injective f := by
  let P := @pack (CoprodI (seedFactor C)) _ (seedCountable C)
  let G := carrier (completion P)
  let f : { f : CoprodI (seedFactor C) →* G // Injective f } :=
    intoLimit (stages P) (stageStep P) 0
  let a (n : ℕ) : G := f.1 (seedGenerator C false n)
  let b (n : ℕ) : G := f.1 (seedGenerator C true n)
  have ha (n : ℕ) : orderOf (a n) = n :=
    (orderOf_injective _ f.2 _).trans (seedGenerator_order C false n)
  have hb (n : ℕ) : orderOf (b n) = n :=
    (orderOf_injective _ f.2 _).trans (seedGenerator_order C true n)
  have hab (n : ℕ) (hn : n ≠ 1) : orderOf (a n * b n) = 0 := by
    change orderOf (f.1 _ * f.1 _) = 0
    rw [← map_mul, orderOf_injective _ f.2]
    exact seed_pair C n hn
  have htb (n : ℕ) (hn : n ≠ 1) : orderOf ((a 0)⁻¹ * b n) = 0 := by
    change orderOf ((f.1 _)⁻¹ * f.1 _) = 0
    rw [← map_inv, ← map_mul, orderOf_injective _ f.2]
    exact seed_decomposition C n hn
  refine ⟨G, inferInstance, f.1.comp (of (M := seedFactor C) (i := none)),
    rootableByOfPowLeftSurj G ℕ (fun hn => powerSurjectiveOfConjugacy (completion_conj P) a ha hn),
    inferInstance, simpleOfConjugacy (completion_conj P) (a 0) (ha 0) a b ha hb hab htb, ?_⟩
  exact f.2.comp (of_injective none)

private theorem simpleQuotientPreserving {D G : Type u} [Group D] [Group G]
    [IsSimpleGroup D] (j : D →* G) (hj : Injective j)
    (hgen : ∀ N : Subgroup G, N.Normal → (∀ x, j x ∈ N) → N = ⊤) :
    ∃ (N : Subgroup G) (_ : N.Normal), IsSimpleGroup (G ⧸ N) ∧
      Injective ((QuotientGroup.mk' N).comp j) := by
  classical
  obtain ⟨d, hd⟩ := exists_ne (1 : D)
  let s : Set (Subgroup G) := {N | N.Normal ∧ j d ∉ N}
  have hjd : j d ≠ 1 := fun h => hd (hj (h.trans j.map_one.symm))
  obtain ⟨N, hN, hmax⟩ := zorn_le₀ s (fun c hc hchain => by
    by_cases hn : c.Nonempty
    · have hmem {x : G} : x ∈ sSup c ↔ ∃ K ∈ c, x ∈ K :=
        mem_sSup_of_directedOn hn hchain.directedOn
      refine ⟨sSup c, ⟨⟨?_⟩, ?_⟩, fun K hK => le_sSup hK⟩
      · intro x hx g
        obtain ⟨K, hK, hxK⟩ := hmem.mp hx
        exact hmem.mpr ⟨K, hK, (hc hK).1.conj_mem x hxK g⟩
      · rintro hx
        obtain ⟨K, hK, hxK⟩ := hmem.mp hx
        exact (hc hK).2 hxK
    · have hc' : c = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
      exact ⟨⊥, ⟨inferInstance, by simpa using hjd⟩, by simp [hc']⟩)
  have hn : N.Normal := hN.1
  let q := QuotientGroup.mk' N
  have hq : Surjective q := QuotientGroup.mk'_surjective N
  have hqd : q (j d) ≠ 1 := fun hh => hN.2 (by simpa [q] using hh)
  have hker : (q.comp j).ker = ⊥ :=
    (MonoidHom.normal_ker (q.comp j)).eq_bot_or_eq_top.resolve_right (fun he =>
      hqd (show d ∈ (q.comp j).ker by rw [he]; exact mem_top d))
  have hinj : Injective (q.comp j) := (MonoidHom.ker_eq_bot_iff _).mp hker
  refine ⟨N, hn, ?_, hinj⟩
  refine { toNontrivial := ⟨⟨q (j d), 1, hqd⟩⟩, eq_bot_or_eq_top_of_normal := ?_ }
  intro K hk
  let L := K.comap q
  have hL : L.Normal := hk.comap q
  have hNL : N ≤ L := fun x hx => by
    change q x ∈ K
    rw [show q x = 1 by simpa [q] using hx]
    exact K.one_mem
  by_cases hdL : j d ∈ L
  · right
    have hjL : L.comap j = ⊤ :=
      ((hL.comap j).eq_bot_or_eq_top).resolve_left (fun h =>
        hd (Subgroup.mem_bot.mp (h ▸ (show d ∈ L.comap j from hdL))))
    apply comap_injective hq
    rw [comap_top]
    exact hgen L hL (fun x => show x ∈ L.comap j by rw [hjL]; exact mem_top x)
  · left
    apply comap_injective hq
    rw [MonoidHom.comap_bot, QuotientGroup.ker_mk']
    exact le_antisymm (hmax ⟨hL, hdL⟩ hNL) hNL

section

open HNNExtension

private abbrev freeStable (F : Type*) [Group F] :=
  HNNExtension F (⊥ : Subgroup F) ⊥ (MulEquiv.refl _)

private def freeStableLift {F G : Type*} [Group F] [Group G]
    (f : F →* G) (t : G) : freeStable F →* G :=
  HNNExtension.lift f t (by intro a; have ha : (a : F) = 1 := a.2; simp [ha])

private theorem freeStableLift_of {F G : Type*} [Group F] [Group G]
    (f : F →* G) (t : G) (x : F) :
    freeStableLift f t (HNNExtension.of x) = f x := by simp [freeStableLift]

private theorem freeStableLift_t {F G : Type*} [Group F] [Group G]
    (f : F →* G) (t : G) :
    freeStableLift f t HNNExtension.t = t := by simp [freeStableLift]

private theorem freeStableLift_mem_base {F G : Type*} [Group F] [Group G]
    {A B : Subgroup G} (e : A ≃* B) (f : F →* G)
    (hA : ∀ x, f x ∈ A → x = 1) (hB : ∀ x, f x ∈ B → x = 1)
    (x : freeStable F)
    (hx : freeStableLift (HNNExtension.of.comp f) HNNExtension.t x ∈
      (HNNExtension.of (φ := e)).range) :
    x ∈ (HNNExtension.of (φ := MulEquiv.refl (⊥ : Subgroup F))).range := by
  obtain ⟨d⟩ := NormalWord.TransversalPair.nonempty F ⊥ ⊥
  let w := NormalWord.equiv (MulEquiv.refl (⊥ : Subgroup F)) d x
  have h : w.prod (MulEquiv.refl (⊥ : Subgroup F)) = x :=
    (NormalWord.equiv (MulEquiv.refl (⊥ : Subgroup F)) d).left_inv x
  let m : ℤˣ × F → ℤˣ × G := fun a => (a.1, f a.2)
  -- The disjointness hypotheses ensure that mapping the normal word creates no pinch.
  let w' : NormalWord.ReducedWord G A B :=
    ⟨f w.head, w.toList.map m, List.isChain_map_of_isChain m (fun a b hab ha => by
      apply hab
      rcases Int.units_eq_one_or a.1 with he | he
      · rw [he, toSubgroup_one]
        exact hA a.2 (by simpa [m, he] using ha)
      · rw [he, toSubgroup_neg_one]
        exact hB a.2 (by simpa [m, he] using ha)) w.chain⟩
  have hprod : w'.prod e =
      freeStableLift (HNNExtension.of.comp f) HNNExtension.t x := by
    rw [← h]
    change _ = freeStableLift _ _ (w.toReducedWord.prod _)
    simp only [w', NormalWord.ReducedWord.prod, map_mul, map_list_prod, List.map_map,
      freeStableLift_of, MonoidHom.comp_apply, map_zpow, freeStableLift_t, m, Function.comp_def]
  have hnil := HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range e w' (hprod ▸ hx)
  have hn : w.toList = [] := List.map_eq_nil_iff.mp hnil
  refine ⟨w.head, ?_⟩
  rw [← h]
  simp [NormalWord.ReducedWord.prod, hn]

private def extendFree {ι : Type*} {G : Type*} [Group G]
    {A B : Subgroup G} (e : A ≃* B) (f : FreeGroup ι →* G) :
    FreeGroup (Option ι) →* HNNExtension G A B e :=
  FreeGroup.lift (fun i => i.elim HNNExtension.t (fun a => HNNExtension.of (f (FreeGroup.of a))))

private theorem extendFree_spec {ι : Type*} {G : Type*} [Group G]
    {A B : Subgroup G} (e : A ≃* B) (f : FreeGroup ι →* G) (hf : Injective f)
    (hA : ∀ x, f x ∈ A → x = 1) (hB : ∀ x, f x ∈ B → x = 1) :
    Injective (extendFree e f) ∧ ∀ {g : G},
      HNNExtension.of (φ := e) g ∈ (extendFree e f).range → g ∈ f.range := by
  let F := FreeGroup ι
  let i : FreeGroup (Option ι) →* freeStable F :=
    extendFree (MulEquiv.refl (⊥ : Subgroup F)) (MonoidHom.id F)
  let j : freeStable F →* FreeGroup (Option ι) :=
    freeStableLift (FreeGroup.map some) (FreeGroup.of none)
  have hi : j.comp i = MonoidHom.id _ := by
    ext a
    cases a with
    | none => simp [i, j, extendFree, freeStableLift_t]
    | some a =>
      simp only [i, j, extendFree, MonoidHom.comp_apply, FreeGroup.lift_apply_of,
        Option.elim_some, freeStableLift_of, MonoidHom.id_apply]
      exact FreeGroup.map.of
  have hi' : Injective i := by
    apply Function.LeftInverse.injective (g := j)
    intro x
    exact DFunLike.congr_fun hi x
  let k : freeStable F →* HNNExtension G A B e :=
    freeStableLift (HNNExtension.of.comp f) HNNExtension.t
  have hk : k.comp i = extendFree e f := by
    ext a
    cases a <;> simp [i, k, extendFree, freeStableLift_of, freeStableLift_t]
    rfl
  have hpre {z : freeStable F} {g : G} (hz : k z = HNNExtension.of g) :
      ∃ x : F, HNNExtension.of x = z ∧ f x = g := by
    obtain ⟨x, hx⟩ := freeStableLift_mem_base e f hA hB z ⟨g, hz.symm⟩
    exact ⟨x, hx, HNNExtension.of_injective e (by
      simpa [k, ← hx, freeStableLift_of] using hz)⟩
  constructor
  · rw [← hk]
    have hk' : Injective k := by
      apply (MonoidHom.ker_eq_bot_iff k).mp
      rw [eq_bot_iff_forall]
      intro z hz
      obtain ⟨x, hx, hfx⟩ := hpre (g := 1) (by simpa using hz)
      have hx' : x = 1 := hf (hfx.trans f.map_one.symm)
      simp [← hx, hx']
    exact hk'.comp hi'
  · rintro g ⟨x, hx⟩
    obtain ⟨y, _, hy⟩ := hpre (z := i x) (by simpa [← hk] using hx)
    exact ⟨y, hy⟩

end


private def weightedPerm {V K : Type*} [Group K] (p : Equiv.Perm V) (w : V → K) :
    Equiv.Perm (V × K) where
  toFun a := (p a.1, w a.1 * a.2)
  invFun a := (p.symm a.1, (w (p.symm a.1))⁻¹ * a.2)
  left_inv a := by simp
  right_inv a := by simp

private def amalgamWords {F : Type*} [Group F] (c d : F) (i : Fin 4) : F :=
  if i = 0 then c else if i = 1 then d ^ 2 * c * d⁻¹
  else if i = 2 then d ^ 3 * c * (d ^ 3)⁻¹ else d ^ 4 * c * (d ^ 4)⁻¹

private theorem amalgamWords_injective :
    Injective (FreeGroup.lift (amalgamWords (FreeGroup.of false) (FreeGroup.of true))) := by
  let K := FreeGroup (Fin 4)
  let cState : Equiv.Perm (Fin 5) := Equiv.swap 1 2
  let dState : Equiv.Perm (Fin 5) :=
    ⟨fun i => i - 1, fun i => i + 1, by intro i; fin_cases i <;> decide,
      by intro i; fin_cases i <;> decide⟩
  -- At vertex 0 the four loop words return to 0, each multiplying the second
  -- coordinate by its own free generator. Permutations are applied right to left.
  let cw (i : Fin 5) : K :=
    if i = 0 then FreeGroup.of 0 else if i = 1 then FreeGroup.of 1
    else if i = 3 then FreeGroup.of 2 else if i = 4 then FreeGroup.of 3 else 1
  let c := weightedPerm cState cw
  let d := weightedPerm dState (fun _ => (1 : K))
  let f : K →* FreeGroup Bool :=
    FreeGroup.lift (amalgamWords (FreeGroup.of false) (FreeGroup.of true))
  let ev : FreeGroup Bool →* Equiv.Perm (Fin 5 × K) :=
    FreeGroup.lift (fun b => if b then d else c)
  let e := ev.comp f
  have hword (i : Fin 4) (x : K) : e (FreeGroup.of i) (0, x) = (0, FreeGroup.of i * x) := by
    have he : e (FreeGroup.of i) = amalgamWords c d i := by
      change ev ((FreeGroup.lift _) (FreeGroup.of i)) = _
      rw [FreeGroup.lift_apply_of]
      unfold amalgamWords
      split_ifs <;> simp [ev, FreeGroup.lift_apply_of]
    rw [he]
    fin_cases i <;>
      simp [amalgamWords, c, d, weightedPerm, cState, dState, cw, pow_succ,
        Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.swap_apply_def, Equiv.coe_fn_mk]
  have heval (w : K) : ∀ x : K, e w (0, x) = (0, w * x) := by
    refine FreeGroup.induction_on w ?_ hword ?_ ?_
    · intro x; simp
    · intro w hw x
      rw [map_inv, Equiv.Perm.inv_def]
      apply (e (FreeGroup.of w)).injective
      rw [Equiv.apply_symm_apply, hw, mul_inv_cancel_left]
    · intro a b ha hb x
      rw [map_mul, Equiv.Perm.mul_apply, hb, ha, mul_assoc]
  intro a b h
  have hab : e a (0, 1) = e b (0, 1) :=
    congrArg (fun w => ev w (0, 1)) h
  simpa [heval] using hab


private abbrev rankTwoFactors : Fin 5 → Type u := fun _ => FreeGroup (ULift.{u} Bool)

private theorem freeGroup_countable (X : Type*) [Countable X] : Countable (FreeGroup X) :=
  (show Surjective (@FreeGroup.mk X) from Quot.mk_surjective).countable

private theorem rankTwo_noncommuting :
    let c := FreeGroup.of (ULift.up false : ULift.{u} Bool)
    let d := FreeGroup.of (ULift.up true : ULift.{u} Bool)
    c * d ≠ d * c := by
  intro c d h
  let f := FreeGroup.lift (fun b : ULift.{u} Bool =>
    if b.down then Equiv.swap (1 : Fin 3) 2 else Equiv.swap 0 1)
  have he := congrArg (fun x => f x (0 : Fin 3)) h
  simp only [c, d, f, map_mul, FreeGroup.lift_apply_of, Equiv.Perm.mul_apply,
    Bool.false_eq_true, ite_false, ite_true] at he
  exact (by decide : (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2 0) ≠
    (Equiv.swap 1 2) (Equiv.swap 0 1 0)) he

private theorem cyclicInt_order : orderOf (Multiplicative.ofAdd (1 : ℤ)) = 0 := by
  rw [orderOf_eq_zero_iff']
  intro n hn h
  change (n : ℤ) • (1 : ℤ) = 0 at h
  simp at h
  omega

private theorem freeLetter_order {α : Type*} (a : α) : orderOf (FreeGroup.of a) = 0 := by
  let f := FreeGroup.lift (fun _ : α => Multiplicative.ofAdd (1 : ℤ))
  have h := orderOf_map_dvd f (FreeGroup.of a)
  simp only [f, FreeGroup.lift_apply_of, cyclicInt_order, zero_dvd_iff] at h
  exact h

open scoped commutatorElement in
private theorem adjoinInfiniteOrders {D G : Type u} [Group D] [Group G]
    [IsSimpleGroup D] (hcomm : ¬ IsMulCommutative D) (j : D →* G) (hj : Injective j)
    (a b : G) (hab : Subgroup.closure ({a, b} : Set G) = ⊤) :
    ∃ (H : Type u) (_ : Group H) (k : D →* H) (a' b' : H),
      Injective k ∧ Subgroup.closure ({a', b'} : Set H) = ⊤ ∧
      orderOf a' = 0 ∧ orderOf b' = 0 := by
  classical
  let Z := Multiplicative ℤ
  let z : Z := Multiplicative.ofAdd 1
  let A : G × Z := (a, z)
  let B : G × Z := (b, z)
  let H := Subgroup.closure ({A, B} : Set (G × Z))
  let p := (MonoidHom.fst G Z).comp H.subtype
  let r := (MonoidHom.snd G Z).comp H.subtype
  let a' : H := ⟨A, subset_closure (by simp)⟩
  let b' : H := ⟨B, subset_closure (by simp)⟩
  have hsurj : Surjective p := by
    apply (MonoidHom.range_eq_top).mp
    apply top_unique
    rw [← hab, closure_le]
    intro x hx
    rcases (Set.mem_insert_iff.mp hx) with rfl | hx
    · exact ⟨a', rfl⟩
    · obtain rfl := Set.mem_singleton_iff.mp hx
      exact ⟨b', rfl⟩
  have hD : _root_.commutator D = ⊤ :=
    (show (_root_.commutator D).Normal by infer_instance).eq_bot_or_eq_top.resolve_left
      (fun h => hcomm ((_root_.commutator_eq_bot_iff D).mp h))
  -- Lift commutators along the first projection. Their second coordinates are trivial.
  let l : D →* G × Z := j.prod 1
  have hl (x : D) : l x ∈ H := by
    suffices _root_.commutator D ≤ H.comap l by
      exact this (by rw [hD]; exact mem_top x)
    rw [_root_.commutator_def, Subgroup.commutator_le]
    intro x _ y _
    obtain ⟨X, hX⟩ := hsurj (j x)
    obtain ⟨Y, hY⟩ := hsurj (j y)
    have hp : p ⁅X, Y⁆ = j ⁅x, y⁆ := by
      rw [map_commutatorElement, hX, hY, map_commutatorElement]
    have hr : r ⁅X, Y⁆ = 1 := by
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact mul_comm (r X) (r Y)
    change l ⁅x, y⁆ ∈ H
    rw [← (show H.subtype ⁅X, Y⁆ = l ⁅x, y⁆ from Prod.ext hp hr)]
    exact (⁅X, Y⁆ : H).2
  have horder (x : H) (hx : r x = z) : orderOf x = 0 := by
    have h := orderOf_map_dvd r x
    rw [hx, cyclicInt_order, zero_dvd_iff] at h
    exact h
  refine ⟨H, inferInstance, l.codRestrict H hl, a', b',
    fun x y h => hj (congrArg (fun w : H => w.1.1) h), ?_,
    horder a' rfl, horder b' rfl⟩
  apply Subgroup.map_injective H.subtype_injective
  rw [MonoidHom.map_closure, Set.image_pair, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  rfl

private theorem avoidCyclicSubgroups {G F : Type*} [Group G] [Group F]
    (k : Fin 5 → F →* G) (hpair : Pairwise fun i j => Disjoint (k i).range (k j).range)
    (g : Fin 3 → G) (hg : ∀ i, orderOf (g i) = 0) :
    ∃ i, ∀ j, Disjoint (k i).range (zpowers (g j)) := by
  classical
  by_contra hn
  push Not at hn
  choose p hp using hn
  have hpinj : Injective p := by
    intro i j he
    by_contra hij
    have hx := hp i
    have hy := hp j
    rw [← he] at hy
    rw [disjoint_iff_inf_le, IsConcreteLE.le_iff] at hx hy
    push Not at hx hy
    obtain ⟨x, hx, hx1⟩ := hx
    obtain ⟨y, hy, hy1⟩ := hy
    obtain ⟨n, hn⟩ := mem_zpowers_iff.mp hx.2
    obtain ⟨m, hm⟩ := mem_zpowers_iff.mp hy.2
    have hn0 : n ≠ 0 := fun h => hx1 (by simp [← hn, h])
    have hm0 : m ≠ 0 := fun h => hy1 (by simp [← hm, h])
    have heq : x ^ m = y ^ n := by rw [← hn, ← hm, ← zpow_mul, ← zpow_mul, mul_comm n m]
    have hmem : x ^ m ∈ (k i).range ⊓ (k j).range :=
      ⟨(k i).range.zpow_mem hx.1 m, heq.symm ▸ (k j).range.zpow_mem hy.1 n⟩
    have hzero : (g (p i)) ^ (n * m) = 1 := by
      have h := (disjoint_iff_inf_le.mp (hpair hij)) hmem
      simpa [← hn, ← zpow_mul] using h
    have hz := orderOf_dvd_iff_zpow_eq_one.mpr hzero
    rw [hg, Nat.cast_zero, zero_dvd_iff] at hz
    exact (mul_ne_zero hn0 hm0) hz
  have h := Fintype.card_le_of_injective _ hpinj
  simp at h


private theorem rankTwoFactors_disjoint :
    Pairwise fun i j : Fin 5 =>
      (Disjoint (CoprodI.of (M := rankTwoFactors.{u}) (i := i)).range
        (CoprodI.of (M := rankTwoFactors.{u}) (i := j)).range) := by
  intro i j hij
  rw [disjoint_iff_inf_le]
  rintro _ ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
  let r : CoprodI rankTwoFactors.{u} →* FreeGroup (ULift.{u} Bool) :=
    CoprodI.lift (fun k => if k = i then MonoidHom.id _ else 1)
  have hx := congrArg r hy
  simp [r, CoprodI.lift_of, hij.symm, MonoidHom.id_apply] at hx
  simp [← hx]

private theorem twoFactorCoprod_countable (C : Type u) [Group C] [Countable C]
    (F : Type u) [Group F] [Countable F] : Countable (CoprodI (twoFactorFamily C F)) :=
  have : ∀ b, Countable (twoFactorFamily C F b) := fun b => by
    cases b
    · exact Countable.of_equiv C Equiv.ulift.symm
    · exact Countable.of_equiv F Equiv.ulift.symm
  @Function.Surjective.countable _ _ (freeMonoidCountable (Σ b, twoFactorFamily C F b)) _
    (Con.mk'_surjective (c := _))

private theorem simpleSeed (C : Type u) [Group C] [Countable C] :
    ∃ (D : Type u) (_ : Group D) (_ : Countable D) (_ : IsSimpleGroup D)
      (i : C →* D) (k : Fin 5 → FreeGroup (ULift.{u} Bool) →* D),
      Injective i ∧ (∀ b, Injective (k b)) ∧
      Pairwise fun b c => Disjoint (k b).range (k c).range := by
  let F := CoprodI rankTwoFactors.{u}
  have hcount : Countable F :=
    have : ∀ i, Countable (rankTwoFactors.{u} i) := fun _ => freeGroup_countable _
    @Function.Surjective.countable _ _ (freeMonoidCountable (Σ i, rankTwoFactors.{u} i)) _
      (Con.mk'_surjective (c := _))
  let P := CoprodI (twoFactorFamily C F)
  obtain ⟨D, _, d, _, hcountD, hsimple, hd⟩ :=
    @exists_countable_simple_divisible_embedding P _ (@twoFactorCoprod_countable C _ _ F _ hcount)
  let l : C →* P :=
    (CoprodI.of (i := false)).comp MulEquiv.ulift.symm.toMonoidHom
  let r : F →* P :=
    (CoprodI.of (i := true)).comp MulEquiv.ulift.symm.toMonoidHom
  have hl : Injective l := (of_injective false).comp MulEquiv.ulift.symm.injective
  have hr : Injective r := (of_injective true).comp MulEquiv.ulift.symm.injective
  let k (b : Fin 5) := (d.comp r).comp (CoprodI.of (M := rankTwoFactors.{u}) (i := b))
  refine ⟨D, inferInstance, hcountD, hsimple, d.comp l, k, hd.comp hl,
    fun b => (hd.comp hr).comp (of_injective b), ?_⟩
  intro b c hbc
  rw [disjoint_iff_inf_le]
  rintro _ ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
  have hxy := (hd.comp hr) hy
  have hm : CoprodI.of (M := rankTwoFactors.{u}) (i := b) x ∈
      (CoprodI.of (M := rankTwoFactors.{u}) (i := b)).range ⊓
        (CoprodI.of (M := rankTwoFactors.{u}) (i := c)).range := ⟨⟨x, rfl⟩, ⟨y, hxy⟩⟩
  have he := (disjoint_iff_inf_le.mp (rankTwoFactors_disjoint hbc)) hm
  rw [mem_bot] at he
  change (d.comp r) (CoprodI.of x) ∈ ⊥
  simp [he]

private theorem cyclicRange {F G H : Type*} [Group F] [Group G] [Group H]
    (f : F →* G) (i : G →* H) (hi : Injective i) (t : G)
    (hd : Disjoint f.range (zpowers t)) (x : G)
    (hx : x ∈ f.range) (ht : i x ∈ zpowers (i t)) : x = 1 := by
  obtain ⟨n, hn⟩ := mem_zpowers_iff.mp ht
  have hxn : t ^ n = x := hi (by rwa [map_zpow])
  exact (disjoint_iff_inf_le.mp hd) (show x ∈ f.range ⊓ zpowers t from
    ⟨hx, mem_zpowers_iff.mpr ⟨n, hxn⟩⟩)

private def fourIndices (i : Fin 4) : Option (Option (ULift.{u} Bool)) :=
  if i = 0 then some (some (ULift.up false))
  else if i = 1 then some (some (ULift.up true))
  else if i = 2 then some none else none

private theorem fourIndices_injective : Injective fourIndices.{u} := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [fourIndices]

/-- Every countable group embeds in a simple group in the same universe generated by at
most six elements. -/
public theorem exists_simple_embedding_rank_le_six (C : Type u) [Group C] [Countable C] :
    ∃ (S : Type u) (_ : Group S) (_ : Group.FG S) (f : C →* S),
      IsSimpleGroup S ∧ Function.Injective f ∧ Group.rank S ≤ 6 := by
  classical
  obtain ⟨D, _, _, _, j, k, hj, hk, hkd⟩ := simpleSeed C
  have hcomm : ¬ IsMulCommutative D := by
    intro h
    apply rankTwo_noncommuting.{u}
    apply hk 0
    simp only [map_mul]
    exact mul_comm' _ _
  obtain ⟨G, _, i, hi, ⟨a, b, hab⟩, _⟩ := exists_embedding_two_generator_preserving_prime_orders D
  obtain ⟨H, _, l, a, b, hl, hab, ha, hb⟩ := adjoinInfiniteOrders hcomm i hi a b hab
  let F := FreeGroup (ULift.{u} Bool)
  let tD : D := k 0 (FreeGroup.of (ULift.up false))
  let y := l tD
  have hy : orderOf y = 0 := by
    rw [orderOf_injective l hl, orderOf_injective (k 0) (hk 0), freeLetter_order]
  let v (i : Fin 3) : H := if i = 0 then a else if i = 1 then b else y
  have hv (i : Fin 3) : orderOf (v i) = 0 := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hy
  let K (i : Fin 5) : F →* H := l.comp (k i)
  have hK : Pairwise fun i j => Disjoint (K i).range (K j).range := by
    intro i j hij
    rw [disjoint_iff_inf_le]
    rintro _ ⟨⟨x, rfl⟩, ⟨z, hz⟩⟩
    have hmem : k i x ∈ (k i).range ⊓ (k j).range := ⟨⟨x, rfl⟩, ⟨z, hl hz⟩⟩
    have he : k i x = 1 := disjoint_iff_inf_le.mp (hkd hij) hmem
    simp [K, he]
  obtain ⟨m, hm⟩ := avoidCyclicSubgroups K hK v hv
  have hmem (r : Fin 3) (x : F) (hx : K m x ∈ zpowers (v r)) : x = 1 := by
    have hinj : Injective (K m) := hl.comp (hk m)
    apply hinj
    rw [(K m).map_one]
    exact disjoint_iff_inf_le.mp (hm r) (show K m x ∈ (K m).range ⊓ zpowers (v r) from
      ⟨⟨x, rfl⟩, hx⟩)
  let e₁ := cyclicEquiv (ha.trans hy.symm)
  let H₁ := HNNExtension H (zpowers a) (zpowers y) e₁
  let i₁ : H →* H₁ := HNNExtension.of
  let t₁ : H₁ := HNNExtension.t
  have hi₁ : Injective i₁ := HNNExtension.of_injective e₁
  let p := extendFree e₁ (K m)
  obtain ⟨hp, hpbase⟩ := extendFree_spec e₁ (K m) (hl.comp (hk m)) (hmem 0) (hmem 2)
  have he₁ : i₁ y = t₁ * i₁ a * t₁⁻¹ := by
    simpa [i₁, t₁, e₁, cyclicEquiv_generator] using
      HNNExtension.equiv_eq_conj (φ := e₁) (⟨a, mem_zpowers a⟩ : zpowers a)
  let e₂ := cyclicEquiv (show orderOf (i₁ b) = orderOf (i₁ y) by
    rw [orderOf_injective i₁ hi₁, orderOf_injective i₁ hi₁, hb, hy])
  let H₂ := HNNExtension H₁ (zpowers (i₁ b)) (zpowers (i₁ y)) e₂
  let i₂ : H₁ →* H₂ := HNNExtension.of
  let t₂ : H₂ := HNNExtension.t
  have hi₂ : Injective i₂ := HNNExtension.of_injective e₂
  -- The second pair of associated subgroups lies entirely in the first HNN base.
  have hpavoid (r : Fin 3) (x : FreeGroup (Option (ULift.{u} Bool)))
      (hx : p x ∈ zpowers (i₁ (v r))) : x = 1 := by
    obtain ⟨n, hn⟩ := mem_zpowers_iff.mp hx
    have hn' : i₁ (v r ^ n) = p x := by rwa [map_zpow]
    have hkn := hpbase ⟨x, hn'.symm⟩
    have hz := cyclicRange (K m) i₁ hi₁ (v r) (hm r) (v r ^ n) hkn
      (mem_zpowers_iff.mpr ⟨n, by rw [map_zpow]⟩)
    apply hp
    rw [p.map_one, ← hn', hz, map_one]
  let p₂ := extendFree e₂ p
  have hp₂ : Injective p₂ := (extendFree_spec e₂ p hp (hpavoid 1) (hpavoid 2)).1
  have he₂ : i₂ (i₁ y) = t₂ * i₂ (i₁ b) * t₂⁻¹ := by
    let a₂ : zpowers (i₁ b) := ⟨i₁ b, mem_zpowers (i₁ b)⟩
    have he : (e₂ a₂ : H₁) = i₁ y := cyclicEquiv_generator _
    calc
      i₂ (i₁ y) = i₂ (e₂ a₂ : H₁) := congrArg i₂ he.symm
      _ = t₂ * i₂ (i₁ b) * t₂⁻¹ := HNNExtension.equiv_eq_conj (φ := e₂) a₂
  let f := p₂.comp (FreeGroup.map fourIndices.{u})
  let c := FreeGroup.of false
  let d := FreeGroup.of true
  let g := FreeGroup.lift (amalgamWords c d)
  let φ := twoFactorAmalgamatingMaps f g
  let P := PushoutI φ
  have hφ (b : Bool) : Injective (φ b) := by
    cases b
    · exact MulEquiv.ulift.symm.injective.comp (hp₂.comp (FreeGroup.map_injective fourIndices_injective))
    · exact MulEquiv.ulift.symm.injective.comp amalgamWords_injective
  let I : H₂ →* P :=
    (PushoutI.of (φ := φ) false).comp MulEquiv.ulift.symm.toMonoidHom
  let J : FreeGroup Bool →* P :=
    (PushoutI.of (φ := φ) true).comp MulEquiv.ulift.symm.toMonoidHom
  have hI : Injective I :=
    (PushoutI.of_injective hφ false).comp MulEquiv.ulift.symm.injective
  let E := I.comp (i₂.comp i₁)
  let jD := E.comp l
  have hjD : Injective jD := ((hI.comp hi₂).comp hi₁).comp hl
  let A := E a
  let B := E b
  let T := I (i₂ t₁)
  let U := I t₂
  let X := J c
  let Y := J d
  have heq (r : Fin 4) : I (f (FreeGroup.of r)) = J (g (FreeGroup.of r)) :=
    (PushoutI.of_apply_eq_base φ false _).trans (PushoutI.of_apply_eq_base φ true _).symm
  have haT : jD tD = T * A * T⁻¹ := by
    simpa [jD, E, T, A, y, map_mul, map_inv] using congrArg (I.comp i₂) he₁
  have hbU : jD tD = U * B * U⁻¹ := by
    simpa [jD, E, U, B, y, map_mul, map_inv] using congrArg I he₂
  have hgenerate (N : Subgroup P) (ha : A ∈ N) (hb : B ∈ N) (ht : T ∈ N) (hu : U ∈ N)
      (hx : X ∈ N) (hy : Y ∈ N) : N = ⊤ := by
    have hH (w : H) : E w ∈ N := by
      suffices (⊤ : Subgroup H) ≤ N.comap E from this (mem_top w)
      rw [← hab, closure_le]
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact ha
      · obtain rfl := Set.mem_singleton_iff.mp hx
        exact hb
    have hH₁ (w : H₁) : I (i₂ w) ∈ N := by
      induction w using HNNExtension.induction_on with
      | of w => exact hH w
      | t => exact ht
      | mul x y hx hy => simpa using N.mul_mem hx hy
      | inv x hx => simpa using N.inv_mem hx
    have hH₂ (w : H₂) : I w ∈ N := by
      induction w using HNNExtension.induction_on with
      | of w => exact hH₁ w
      | t => exact hu
      | mul x y hx hy => simpa using N.mul_mem hx hy
      | inv x hx => simpa using N.inv_mem hx
    have hFree (w : FreeGroup Bool) : J w ∈ N := by
      induction w using FreeGroup.induction_on with
      | one => simp
      | of b => cases b <;> assumption
      | inv_of x hx => simpa using N.inv_mem hx
      | mul x y hx hy => simpa using N.mul_mem hx hy
    apply top_unique
    suffices ∀ w : P, w ∈ N from fun w _ => this w
    intro w
    induction w using PushoutI.induction_on with
    | of r w =>
      cases r
      · exact hH₂ w.down
      · exact hFree w.down
    | base w =>
      rw [← PushoutI.of_apply_eq_base φ false w]
      exact hH₂ _
    | mul _ _ hx hy => exact N.mul_mem hx hy
  have hnormal (N : Subgroup P) (hN : N.Normal) (hD : ∀ x, jD x ∈ N) : N = ⊤ := by
    have ha : A ∈ N := by
      have h := hN.conj_mem _ (hD tD) T⁻¹
      simpa [haT, mul_assoc] using h
    have hb : B ∈ N := by
      have h := hN.conj_mem _ (hD tD) U⁻¹
      simpa [hbU, mul_assoc] using h
    have hword (r : Fin 4) : I (f (FreeGroup.of r)) = amalgamWords X Y r := by
      rw [heq]
      unfold amalgamWords
      simp only [g, FreeGroup.lift_apply_of]
      unfold amalgamWords
      split_ifs <;> simp [X, Y]
    have hx : X ∈ N := by
      have h := hword 0
      change I (f (FreeGroup.of 0)) = X at h
      rw [← h]
      simpa [f, p₂, p, extendFree, fourIndices, K, jD, E, FreeGroup.map.of,
        FreeGroup.lift_apply_of] using hD (k m (FreeGroup.of (ULift.up false)))
    have hcross : Y ^ 2 * X * Y⁻¹ ∈ N := by
      have h := hword 1
      change I (f (FreeGroup.of 1)) = Y ^ 2 * X * Y⁻¹ at h
      rw [← h]
      simpa [f, p₂, p, extendFree, fourIndices, K, jD, E, FreeGroup.map.of,
        FreeGroup.lift_apply_of] using hD (k m (FreeGroup.of (ULift.up true)))
    -- Dividing the crossed word by a conjugate of X isolates Y.
    have hy : Y ∈ N := by
      have h := N.mul_mem hcross (N.inv_mem (hN.conj_mem _ hx Y))
      have he : (Y ^ 2 * X * Y⁻¹) * (Y * X * Y⁻¹)⁻¹ = Y := by
        simp only [pow_two, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left,
          mul_inv_cancel_left, mul_inv_cancel, mul_one]
      rwa [he] at h
    have ht : T ∈ N := by
      have h := hword 2
      change I (f (FreeGroup.of 2)) = Y ^ 3 * X * (Y ^ 3)⁻¹ at h
      have h' : I (f (FreeGroup.of 2)) ∈ N := h.symm ▸ hN.conj_mem _ hx (Y ^ 3)
      simpa [f, p₂, p, extendFree, fourIndices, T, FreeGroup.map.of,
        FreeGroup.lift_apply_of] using h'
    have hu : U ∈ N := by
      have h := hword 3
      change I (f (FreeGroup.of 3)) = Y ^ 4 * X * (Y ^ 4)⁻¹ at h
      have h' : I (f (FreeGroup.of 3)) ∈ N :=
        h.symm ▸ hN.conj_mem _ hx (Y ^ 4)
      simpa [f, p₂, extendFree, fourIndices, U, FreeGroup.map.of, FreeGroup.lift_apply_of] using h'
    exact hgenerate N ha hb ht hu hx hy
  let generators : List P := [A, B, T, U, X, Y]
  let s := generators.toFinset
  have hs : Subgroup.closure (s : Set P) = ⊤ := by
    apply hgenerate <;> apply subset_closure <;> simp [s, generators]
  have hcard : s.card ≤ 6 := generators.toFinset_card_le
  have hFG : Group.FG P := Group.fg_iff'.mpr ⟨s.card, s, rfl, hs⟩
  obtain ⟨N, _, hsimple, hpres⟩ := simpleQuotientPreserving jD hjD hnormal
  let q := QuotientGroup.mk' N
  have hq : Surjective q := QuotientGroup.mk'_surjective N
  have hFG' : Group.FG (P ⧸ N) := Group.fg_of_surjective hq
  refine ⟨P ⧸ N, inferInstance, hFG', (q.comp jD).comp j, hsimple, hpres.comp hj, ?_⟩
  exact (Group.rank_le_of_surjective q hq).trans ((Group.rank_le hs).trans hcard)

end Group

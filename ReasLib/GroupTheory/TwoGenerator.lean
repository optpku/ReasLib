module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Rank
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Group.ULift
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.Logic.Equiv.List
import Mathlib.Tactic.NormNum

public section

namespace Group

open Multiplicative (ofAdd toAdd)
open RegularWreathProduct

universe u

variable {D : Type*} [Group D]

private def baseHom : (ℤ → D) →* D ≀ᵣ Multiplicative ℤ where
  toFun f := ⟨fun x ↦ f x.toAdd, 1⟩
  map_one' := rfl
  map_mul' f g := by
    apply RegularWreathProduct.ext
    · funext x
      simp [Pi.mul_apply]
    · simp

private theorem baseHom_injective : Function.Injective (baseHom (D := D)) := by
  intro f g h
  funext i
  exact congrArg (fun w : D ≀ᵣ Multiplicative ℤ ↦ w.left (ofAdd i)) h

private def shift (n : ℤ) : D ≀ᵣ Multiplicative ℤ :=
  inl (ofAdd n)

private theorem shift_zpow (n : ℤ) : (shift (D := D) 1) ^ n = shift n := by
  unfold shift
  rw [← map_zpow]
  congr 1
  apply Multiplicative.toAdd.injective
  change n • (1 : ℤ) = n
  simp

private theorem shift_conj (n : ℤ) (f : ℤ → D) :
    shift n * baseHom f * (shift n)⁻¹ = baseHom (fun i ↦ f (i - n)) := by
  apply RegularWreathProduct.ext
  · funext x
    simp [shift, baseHom, Pi.mul_apply, Pi.inv_apply]
    congr 1
    change -n + x.toAdd = x.toAdd - n
    omega
  · simp [shift, baseHom]

private def single (i : ℤ) : D →* D ≀ᵣ Multiplicative ℤ :=
  baseHom.comp (MonoidHom.mulSingle (fun _ : ℤ ↦ D) i)

private theorem single_injective (i : ℤ) : Function.Injective (single (D := D) i) :=
  baseHom_injective.comp (Pi.mulSingle_injective (M := fun _ : ℤ ↦ D) i)

private theorem single_apply (i j : ℤ) (a : D) :
    (single i a).left (ofAdd j) = if j = i then a else 1 := by
  by_cases h : j = i
  · subst j
    simp [single, baseHom]
  · simp [single, baseHom, h]

private theorem shift_conj_single (n i : ℤ) (a : D) :
    shift n * single i a * (shift n)⁻¹ = single (i + n) a := by
  change shift n * baseHom (Pi.mulSingle i a) * (shift n)⁻¹ = _
  rw [shift_conj]
  apply RegularWreathProduct.ext
  · funext x
    change Pi.mulSingle (M := fun _ : ℤ ↦ D) i a (x.toAdd - n) = (single (i + n) a).left (ofAdd x.toAdd)
    rw [single_apply]
    by_cases h : x.toAdd = i + n
    · have he : x.toAdd - n = i := by omega
      rw [he, Pi.mulSingle_eq_same, ite_eq_left h]
    · have he : x.toAdd - n ≠ i := by omega
      simp [h, Pi.mulSingle_eq_of_ne he]
  · rfl

private def step (a : D) (i : ℤ) : D := if 0 ≤ i then a else 1

private theorem step_comm_shift (a : D) :
    baseHom (step a) * shift 1 * (baseHom (step a))⁻¹ * (shift 1)⁻¹ = single 0 a := by
  calc
    _ = baseHom (step a) * (shift 1 * (baseHom (step a))⁻¹ * (shift 1)⁻¹) := by
      simp only [mul_assoc]
    _ = baseHom (fun i ↦ step a i * (step a (i - 1))⁻¹) := by
      rw [← map_inv, shift_conj, ← map_mul]
      rfl
    _ = single 0 a := by
      apply RegularWreathProduct.ext
      · funext x
        change step a x.toAdd * (step a (x.toAdd - 1))⁻¹ =
          (single 0 a).left (ofAdd x.toAdd)
        rw [single_apply]
        rcases lt_trichotomy x.toAdd 0 with h | h | h
        · simp [step, h.ne, not_le.mpr h, show ¬ 1 ≤ x.toAdd by omega]
        · simp [step, h]
        · simp [step, h.ne', h.le, show 1 ≤ x.toAdd by omega]
      · rfl

private theorem wreath_prime_order {p : ℕ} (hp : p.Prime)
    (x : D ≀ᵣ Multiplicative ℤ) (hx : orderOf x = p) :
    ∃ d : D, orderOf d = p := by
  have hxpow : x ^ p = 1 := by rw [← hx, pow_orderOf_eq_one]
  have hright : x.right = 1 := by
    have hpow : x.right ^ p = 1 := by
      simpa only [map_pow, map_one, rightHom_eq_right] using
        congrArg (rightHom : D ≀ᵣ Multiplicative ℤ →* Multiplicative ℤ) hxpow
    have hz : (p : ℤ) * x.right.toAdd = 0 := by
      simpa [toAdd_pow, nsmul_eq_mul] using congrArg toAdd hpow
    apply Multiplicative.toAdd.injective
    exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hp.ne_zero)
  let f : ℤ → D := fun i ↦ x.left (ofAdd i)
  have hbase : baseHom f = x := RegularWreathProduct.ext (by rfl) hright.symm
  have hfpow : f ^ p = 1 := baseHom_injective (by rw [map_pow, hbase, hxpow, map_one])
  have hf : f ≠ 1 := by
    intro h
    rw [h, map_one] at hbase
    exact hp.ne_one (by rw [← hx, ← hbase, orderOf_one])
  obtain ⟨i, hi⟩ : ∃ i, f i ≠ 1 := by
    by_contra! h
    exact hf (funext h)
  exact ⟨f i, @orderOf_eq_prime D _ _ p ⟨hp⟩
    (by simpa only [Pi.pow_apply, Pi.one_apply] using congrFun hfpow i) hi⟩

private def coord (n : ℕ) : ℤ := 2 ^ (n + 1)

private theorem coord_injective : Function.Injective coord := by
  intro m n h
  have hpow := pow_right_injective₀ (by norm_num : (0 : ℤ) < 2)
    (by norm_num : (2 : ℤ) ≠ 1) h
  omega

private theorem coord_ge_two (n : ℕ) : 2 ≤ coord n := by
  have h : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  unfold coord
  rw [pow_succ]
  omega

private theorem coord_even (n : ℕ) : coord n = 2 * 2 ^ n := by
  simp [coord, pow_succ']

private noncomputable def lamps (e : ℕ → D) (i : ℤ) : D ≀ᵣ Multiplicative ℤ := by
  classical
  exact if i = 1 then shift 1
    else if h : ∃ n, coord n = i then baseHom (step (e h.choose)) else 1

private theorem lamps_coord (e : ℕ → D) (n : ℕ) :
    lamps e (coord n) = baseHom (step (e n)) := by
  classical
  have h : ∃ m, coord m = coord n := ⟨n, rfl⟩
  rw [lamps, ite_eq_right (show coord n ≠ 1 by have := coord_ge_two n; omega), dite_eq_left h,
    coord_injective h.choose_spec]

private theorem lamps_overlap (e : ℕ → D) (n : ℕ) (i : ℤ)
    (hi : lamps e i ≠ 1) (hj : lamps e (i - (coord n - 1)) ≠ 1) :
    i = coord n := by
  have support (j : ℤ) (hj : lamps e j ≠ 1) : j = 1 ∨ ∃ m, coord m = j := by
    by_contra! h
    exact hj (by simp [lamps, h.1, not_exists.mpr h.2])
  have hn := coord_ge_two n
  rcases support i hi with h | ⟨k, hk⟩
  · rcases support _ hj with hj' | ⟨m, hm⟩
    · omega
    · have := coord_ge_two m
      omega
  · rcases support _ hj with hj' | ⟨m, hm⟩
    · omega
    · rw [coord_even k] at hk
      rw [coord_even m] at hm
      have he := coord_even n
      omega

private theorem isolate_lamp (e : ℕ → D) (n : ℕ) :
    baseHom (lamps e) * (shift (coord n - 1) * baseHom (lamps e) *
        (shift (coord n - 1))⁻¹) * (baseHom (lamps e))⁻¹ *
        (shift (coord n - 1) * baseHom (lamps e) * (shift (coord n - 1))⁻¹)⁻¹ =
      single (coord n) (single 0 (e n)) := by
  rw [shift_conj, ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
  apply RegularWreathProduct.ext
  · funext x
    let i := x.toAdd
    change lamps e i * lamps e (i - (coord n - 1)) * (lamps e i)⁻¹ *
      (lamps e (i - (coord n - 1)))⁻¹ =
      (single (coord n) (single 0 (e n))).left (ofAdd i)
    rw [single_apply]
    by_cases hi : i = coord n
    · rw [ite_eq_left hi, hi, lamps_coord, show coord n - (coord n - 1) = 1 by omega]
      simpa [lamps] using step_comm_shift (e n)
    · rw [ite_eq_right hi]
      by_cases h : lamps e i = 1
      · simp [h]
      · have h' : lamps e (i - (coord n - 1)) = 1 := by
          by_contra hn
          exact hi (lamps_overlap e n i h hn)
        simp [h']
  · rfl

/-- Every countable group embeds in a group in the same universe generated by two elements.
The overgroup has an element of order `p` exactly when the original group does, for every
prime `p`. -/
theorem exists_embedding_two_generator_preserving_prime_orders
    (C : Type u) [Group C] [Countable C] :
    ∃ (G : Type u) (_ : Group G) (f : C →* G), Function.Injective f ∧
      (∃ a b : G, Subgroup.closure ({a, b} : Set G) = ⊤) ∧
      ∀ p : ℕ, p.Prime → ((∃ x : C, orderOf x = p) ↔ ∃ y : G, orderOf y = p) := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat C
  let a := baseHom (lamps e)
  let b : (C ≀ᵣ Multiplicative ℤ) ≀ᵣ Multiplicative ℤ := shift 1
  let H := Subgroup.closure ({a, b} : Set _)
  have ha : a ∈ H := Subgroup.subset_closure (by simp)
  have hb : b ∈ H := Subgroup.subset_closure (by simp)
  have hs (i : ℤ) : shift i ∈ H := by
    rw [← shift_zpow]
    exact H.zpow_mem hb i
  let j : C →* (C ≀ᵣ Multiplicative ℤ) ≀ᵣ Multiplicative ℤ :=
    (single 0).comp (single 0)
  have hj : Function.Injective j := (single_injective 0).comp (single_injective 0)
  have hjH (c : C) : j c ∈ H := by
    obtain ⟨n, rfl⟩ := he c
    have hx : shift (coord n - 1) * a * (shift (coord n - 1))⁻¹ ∈ H :=
      H.mul_mem (H.mul_mem (hs _) ha) (H.inv_mem (hs _))
    have hy : single (coord n) (single 0 (e n)) ∈ H := by
      rw [← isolate_lamp e n]
      exact H.mul_mem (H.mul_mem (H.mul_mem ha hx) (H.inv_mem ha)) (H.inv_mem hx)
    have hz := H.mul_mem (H.mul_mem (hs (-coord n)) hy) (H.inv_mem (hs (-coord n)))
    rw [shift_conj_single, add_neg_cancel] at hz
    exact hz
  let f := j.codRestrict H hjH
  refine ⟨H, inferInstance, f, fun _ _ h ↦ hj (congrArg Subtype.val h), ?_, ?_⟩
  · let a' : H := ⟨a, ha⟩
    let b' : H := ⟨b, hb⟩
    refine ⟨a', b', Subgroup.map_injective H.subtype_injective ?_⟩
    rw [MonoidHom.map_closure, Set.image_pair]
    change H = (⊤ : Subgroup H).map H.subtype
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  · intro p hp
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨f c, (orderOf_injective f (fun _ _ h ↦ hj (congrArg Subtype.val h)) c).trans hc⟩
    · rintro ⟨y, hy⟩
      have hy' : orderOf (H.subtype y) = p :=
        (orderOf_injective H.subtype H.subtype_injective y).trans hy
      obtain ⟨x, hx⟩ := wreath_prime_order hp _ hy'
      exact wreath_prime_order hp x hx

open scoped DirectSum

private abbrev Seed (p : ℕ → ℕ) (S : Set ℕ) :=
  ⨁ i : S, ZMod (p i)

private theorem seed_countable (p : ℕ → ℕ) (S : Set ℕ) :
    Countable (ULift.{u} (Multiplicative (Seed p S))) := by
  classical
  have h (i : S) : Countable (ZMod (p i)) := ZMod.intCast_surjective.countable
  choose enc henc using fun i : S ↦ @Countable.exists_injective_nat (ZMod (p i)) (h i)
  let F := fun w : Σ s : Finset S, ∀ i : s, {x : ZMod (p i.1) // x ≠ 0} ↦
    (⟨w.1, fun i ↦ enc i.1 (w.2 i).1⟩ : Σ s : Finset S, s → ℕ)
  have hF : Function.Injective F := by
    rintro ⟨s, x⟩ ⟨t, y⟩ hxy
    have hst : s = t := congrArg Sigma.fst hxy
    subst t
    have hfun := Sigma.mk.inj_iff.mp hxy
    congr
    funext i
    exact Subtype.ext (henc i.1 (congrFun (eq_of_heq hfun.2) i))
  exact (hF.comp (DFinsupp.sigmaFinsetFunEquiv.injective.comp ULift.down_injective)).countable

private theorem seed_prime_orders (p : ℕ → ℕ) (hp : ∀ n, (p n).Prime)
    (S : Set ℕ) {q : ℕ} (hq : q.Prime) :
    (∃ x : ULift.{u} (Multiplicative (Seed p S)), orderOf x = q) ↔
      ∃ i : S, p i = q := by
  classical
  let e : ULift.{u} (Multiplicative (Seed p S)) ≃* Multiplicative (Seed p S) :=
    { Equiv.ulift with map_mul' := fun _ _ ↦ rfl }
  have hord (x : ULift.{u} (Multiplicative (Seed p S))) :
      addOrderOf (e x).toAdd = orderOf x := (e.orderOf_eq x)
  constructor
  · rintro ⟨x, hx⟩
    have hh := (hord x).trans hx
    let v : Seed p S := (e x).toAdd
    have hv : v ≠ 0 := by
      intro hz
      exact hq.ne_one (by rw [← hh, show (e x).toAdd = 0 from hz, addOrderOf_zero])
    obtain ⟨i, hi⟩ : ∃ i : S, v i ≠ 0 := by
      by_contra! h
      exact hv (DFinsupp.ext h)
    have hdiv : addOrderOf (v i) ∣ q :=
      (addOrderOf_map_dvd (DFinsupp.evalAddMonoidHom i) v).trans (dvd_of_eq hh)
    have hqi : addOrderOf (v i) = q :=
      ((Nat.dvd_prime hq).mp hdiv).resolve_left (mt AddMonoid.addOrderOf_eq_one_iff.mp hi)
    have hdiv' : addOrderOf (v i) ∣ p i := by
      apply addOrderOf_dvd_of_nsmul_eq_zero
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    exact ⟨i, ((Nat.dvd_prime (hp i)).mp (hqi ▸ hdiv')).resolve_left hq.ne_one |>.symm⟩
  · rintro ⟨i, hi⟩
    let v : Seed p S := DirectSum.of (fun j : S ↦ ZMod (p j)) i 1
    refine ⟨e.symm (ofAdd v), ?_⟩
    rw [← hord, MulEquiv.apply_symm_apply]
    change addOrderOf (DirectSum.of (fun j : S ↦ ZMod (p j)) i 1) = q
    rw [addOrderOf_injective _ (DirectSum.of_injective i), ZMod.addOrderOf_one, hi]

private theorem fg_rank_of_pair {G : Type*} [Group G] {a b : G}
    (h : Subgroup.closure ({a, b} : Set G) = ⊤) : ∃ _ : FG G, rank G ≤ 2 := by
  classical
  let s : Finset G := {a, b}
  have hs : Subgroup.closure (s : Set G) = ⊤ := by simpa [s] using h
  have hf : FG G := fg_iff'.2 ⟨s.card, s, rfl, hs⟩
  exact ⟨hf, (@rank_le G _ hf s hs).trans Finset.card_le_two⟩

private theorem prime_orders_congr {A B : Type*} [Group A] [Group B] (e : A ≃* B) (p : ℕ) :
    (∃ x : A, orderOf x = p) ↔ ∃ y : B, orderOf y = p :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨e x, (e.orderOf_eq x).trans hx⟩,
    fun ⟨y, hy⟩ ↦ ⟨e.symm y, (e.symm.orderOf_eq y).trans hy⟩⟩

/-- There is a continuum-sized family of pairwise nonisomorphic groups of rank at most two.
The family is indexed by subsets of the natural numbers, with different subsets distinguished
by the prime orders that occur in their groups. -/
theorem exists_continuum_many_nonisomorphic_two_generator_groups :
    ∃ (G : Set ℕ → Type u) (_ : ∀ S, Group (G S)) (_ : ∀ S, Group.FG (G S)),
      (∀ S, Group.rank (G S) ≤ 2) ∧ Pairwise fun S T ↦ IsEmpty (G S ≃* G T) := by
  classical
  let primes := Infinite.natEmbedding Nat.Primes
  let p := fun n ↦ (primes n).1
  have hp n : (p n).Prime := (primes n).2
  have hinj : Function.Injective p := fun _ _ h ↦ primes.injective (Subtype.ext h)
  have h (S : Set ℕ) : ∃ (G : Type u) (_ : Group G) (_ : FG G), rank G ≤ 2 ∧
      ∀ n, n ∈ S ↔ ∃ g : G, orderOf g = p n := by
    obtain ⟨G, grp, _, _, ⟨a, b, hab⟩, horders⟩ :=
      @exists_embedding_two_generator_preserving_prime_orders
        (ULift.{u} (Multiplicative (Seed p S))) _ (seed_countable p S)
    obtain ⟨fg, hrank⟩ := @fg_rank_of_pair G grp a b hab
    refine ⟨G, grp, fg, hrank, fun n ↦ ?_⟩
    have hs : (∃ i : S, p i = p n) ↔ n ∈ S :=
      ⟨fun ⟨i, hi⟩ ↦ hinj hi ▸ i.2, fun hn ↦ ⟨⟨n, hn⟩, rfl⟩⟩
    exact hs.symm.trans ((seed_prime_orders p hp S (hp n)).symm.trans (horders _ (hp n)))
  choose G grp fg hG using h
  refine ⟨G, grp, fg, fun S ↦ (hG S).1, fun S T hST ↦ ⟨fun e ↦ hST ?_⟩⟩
  ext n
  exact ((hG S).2 n).trans
    ((@prime_orders_congr (G S) (G T) (grp S) (grp T) e (p n)).trans ((hG T).2 n).symm)

end Group

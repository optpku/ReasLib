module

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Group

@[expose] public section

namespace OrderThreeInversion

/-- The generators `a` and `d` of the order-three inversion presentation. -/
inductive Generator
  | a
  | d
  deriving DecidableEq

/-- The relator `a^3` in the free group on `a` and `d`. -/
abbrev orderThreeRelator : FreeGroup Generator :=
  FreeGroup.of Generator.a ^ (3 : ℕ)

/-- The relator `d⁻¹ a d a`, encoding the conjugation rule `d⁻¹ a d = a⁻¹`. -/
abbrev inversionRelator : FreeGroup Generator :=
  (FreeGroup.of Generator.d)⁻¹ * FreeGroup.of Generator.a *
    FreeGroup.of Generator.d * FreeGroup.of Generator.a

/-- The two relators of the order-three inversion presentation. -/
abbrev relators : Set (FreeGroup Generator) :=
  {orderThreeRelator, inversionRelator}

/-- The group presented by `⟨a, d | a^3 = 1, d⁻¹ a d = a⁻¹⟩`. -/
abbrev Group : Type :=
  PresentedGroup relators

/-- The image of the generator `a` in the presented group. -/
abbrev a : Group :=
  PresentedGroup.of Generator.a

/-- The image of the generator `d` in the presented group. -/
abbrev d : Group :=
  PresentedGroup.of Generator.d

/-- The square of the inverting generator `d`. -/
abbrev dSquare : Group :=
  d ^ (2 : ℕ)

/-- The quotient of the presented group by its center. -/
abbrev centerQuotient : Type :=
  Group ⧸ Subgroup.center Group

end OrderThreeInversion

end

public section

namespace OrderThreeInversion

/-- The cube of the presented generator `a` is the identity. -/
theorem a_cube : a ^ (3 : ℕ) = 1 := by
  have h : orderThreeRelator ∈ relators := Set.mem_insert _ _
  simpa only [orderThreeRelator, map_pow, a, PresentedGroup.of] using PresentedGroup.one_of_mem h

/-- Conjugating the presented generator `a` by `d⁻¹` inverts it. -/
theorem d_inv_mul_a_mul_d : d⁻¹ * a * d = a⁻¹ := by
  have h : inversionRelator ∈ relators := Set.mem_insert_of_mem _ (Set.mem_singleton _)
  apply eq_inv_of_mul_eq_one_left
  simpa only [inversionRelator, map_mul, map_inv, a, d, PresentedGroup.of] using
    PresentedGroup.one_of_mem h

private theorem conj_d_a : MulAut.conj d a = a⁻¹ := by
  rw [MulAut.conj_apply]
  calc
    d * a * d⁻¹ = d * (d⁻¹ * a * d)⁻¹ * d⁻¹ := by rw [d_inv_mul_a_mul_d, inv_inv]
    _ = a⁻¹ := by group

private theorem dSquare_mem_center : dSquare ∈ Subgroup.center Group := by
  apply Subgroup.mem_center_iff.mpr
  have hgen : ∀ x : Generator, PresentedGroup.of x ∈ Subgroup.centralizer ({dSquare} : Set Group) := by
    intro x
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    cases x
    · change a * dSquare = dSquare * a
      symm
      apply mul_inv_eq_iff_eq_mul.mp
      change MulAut.conj dSquare a = a
      rw [dSquare, pow_two, map_mul]
      change MulAut.conj d (MulAut.conj d a) = a
      rw [conj_d_a, map_inv, conj_d_a, inv_inv]
    · exact (Commute.refl d).pow_right 2
  intro x
  exact (Subgroup.mem_centralizer_singleton_iff.mp
    (PresentedGroup.generated_by relators _ hgen x))

private theorem d_zpow_even (k : ℤ) : d ^ (2 * k) = dSquare ^ k := by
  rw [zpow_mul, zpow_ofNat]

private theorem d_zpow_mul_a_zpow (j i : ℤ) : ∃ n : ℤ, d ^ j * a ^ i = a ^ n * d ^ j := by
  have comm (k : ℤ) : Commute (d ^ (2 * k)) (a ^ i) := by
    rw [d_zpow_even]
    exact (Subgroup.mem_center_iff.mp ((Subgroup.center Group).zpow_mem dSquare_mem_center k)
      (a ^ i)).symm
  have swap : d * a ^ i = a ^ (-i) * d := by
    apply mul_inv_eq_iff_eq_mul.mp
    change MulAut.conj d (a ^ i) = a ^ (-i)
    rw [map_zpow, conj_d_a, inv_zpow, zpow_neg]
  obtain ⟨k, hk | hk⟩ : ∃ k : ℤ, j = 2 * k ∨ j = 2 * k + 1 := ⟨j / 2, by omega⟩
  · refine ⟨i, ?_⟩
    rw [hk]
    exact (comm k).eq
  · subst j
    refine ⟨-i, ?_⟩
    rw [zpow_add, zpow_one, mul_assoc, swap, ← mul_assoc]
    have hc : Commute (d ^ (2 * k)) (a ^ (-i)) := by
      rw [zpow_neg]
      exact (comm k).inv_right
    rw [hc.eq, mul_assoc]

private theorem exists_normalForm (x : Group) : ∃ i j : ℤ, x = a ^ i * d ^ j := by
  let forms : Subgroup Group :=
    { carrier := {x | ∃ i j : ℤ, x = a ^ i * d ^ j}
      one_mem' := ⟨0, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨i, j, rfl⟩ ⟨k, l, rfl⟩
        obtain ⟨n, hn⟩ := d_zpow_mul_a_zpow j k
        refine ⟨i + n, j + l, ?_⟩
        calc
          (a ^ i * d ^ j) * (a ^ k * d ^ l) = a ^ i * (d ^ j * a ^ k) * d ^ l := by
            simp only [mul_assoc]
          _ = a ^ (i + n) * d ^ (j + l) := by rw [hn, zpow_add, zpow_add]; simp only [mul_assoc]
      inv_mem' := by
        rintro _ ⟨i, j, rfl⟩
        obtain ⟨n, hn⟩ := d_zpow_mul_a_zpow (-j) (-i)
        exact ⟨n, -j, by simpa only [mul_inv_rev, zpow_neg] using hn⟩ }
  exact PresentedGroup.generated_by relators forms (fun x => by
    cases x
    · exact ⟨1, 0, by change a = _; simp⟩
    · exact ⟨0, 1, by change d = _; simp⟩) x

private def dihedralImages : Generator → DihedralGroup 3
  | .a => .r 1
  | .d => .sr 0

private def toDihedral : Group →* DihedralGroup 3 :=
  PresentedGroup.toGroup (f := dihedralImages) fun r hr => by
    rcases (show r = orderThreeRelator ∨ r = inversionRelator from hr) with rfl | rfl
    · simpa only [orderThreeRelator, map_pow, FreeGroup.lift_apply_of, dihedralImages] using
        (DihedralGroup.r_one_pow_n (n := 3))
    · simp [inversionRelator, dihedralImages]

private theorem toDihedral_a : toDihedral a = DihedralGroup.r 1 := rfl

private theorem toDihedral_d : toDihedral d = DihedralGroup.sr 0 := rfl

private theorem toDihedral_surjective : Function.Surjective toDihedral := by
  rintro (i | i)
  · exact ⟨a ^ i.val, by
      rw [map_pow, toDihedral_a, DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]⟩
  · exact ⟨d * a ^ i.val, by
      rw [map_mul, map_pow, toDihedral_d, toDihedral_a, DihedralGroup.r_one_pow,
        ZMod.natCast_zmod_val, DihedralGroup.sr_mul_r, zero_add]⟩

private theorem toDihedral_ker_le : toDihedral.ker ≤ Subgroup.zpowers dSquare := by
  intro x hx
  have hx' := MonoidHom.mem_ker.mp hx
  obtain ⟨i, j, rfl⟩ := exists_normalForm x
  rw [map_mul, map_zpow, map_zpow, toDihedral_a, toDihedral_d] at hx'
  have reflection_even (k : ℤ) : (DihedralGroup.sr 0 : DihedralGroup 3) ^ (2 * k) = 1 :=
    orderOf_dvd_iff_zpow_eq_one.mp (by rw [DihedralGroup.orderOf_sr]; exact ⟨k, rfl⟩)
  obtain ⟨k, hk | hk⟩ : ∃ k : ℤ, j = 2 * k ∨ j = 2 * k + 1 := ⟨j / 2, by omega⟩
  · subst j
    rw [reflection_even, mul_one] at hx'
    have hi : (3 : ℤ) ∣ i := by
      have h := orderOf_dvd_iff_zpow_eq_one.mpr hx'
      rw [DihedralGroup.orderOf_r_one] at h
      exact h
    obtain ⟨m, rfl⟩ := hi
    rw [zpow_mul, zpow_ofNat, a_cube, one_zpow, one_mul, d_zpow_even]
    exact Subgroup.zpow_mem_zpowers dSquare k
  · rw [hk, zpow_add, reflection_even, zpow_one, one_mul, DihedralGroup.r_one_zpow,
      DihedralGroup.r_mul_sr, DihedralGroup.one_def] at hx'
    cases hx'

private theorem center_le_toDihedral_ker : Subgroup.center Group ≤ toDihedral.ker := by
  intro x hx
  have h : toDihedral x ∈ Subgroup.center (DihedralGroup 3) := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨z, rfl⟩ := toDihedral_surjective y
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hx z]
  rw [DihedralGroup.center_eq_bot_of_odd_ne_one (by decide) (by decide)] at h
  exact MonoidHom.mem_ker.mpr (Subgroup.mem_bot.mp h)

/-- The center of the presented group is the cyclic subgroup generated by `d^2`. -/
theorem center_eq_zpowers_dSquare : Subgroup.center Group = Subgroup.zpowers dSquare :=
  le_antisymm (center_le_toDihedral_ker.trans toDihedral_ker_le)
    (Subgroup.zpowers_le.mpr dSquare_mem_center)

private theorem center_eq_toDihedral_ker : Subgroup.center Group = toDihedral.ker :=
  le_antisymm center_le_toDihedral_ker (toDihedral_ker_le.trans center_eq_zpowers_dSquare.ge)

private def integerImages : Generator → Multiplicative ℤ
  | .a => 1
  | .d => Multiplicative.ofAdd 1

private def toInteger : Group →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := integerImages) fun r hr => by
    rcases (show r = orderThreeRelator ∨ r = inversionRelator from hr) with rfl | rfl
    · simp [orderThreeRelator, integerImages]
    · simp [inversionRelator, integerImages]

private theorem toInteger_d : toInteger d = Multiplicative.ofAdd 1 := rfl

/-- The center of the presented group is infinite. -/
instance center_infinite : Infinite (Subgroup.center Group) := by
  let powers : ℤ → Subgroup.center Group :=
    fun k => ⟨dSquare ^ k, (Subgroup.center Group).zpow_mem dSquare_mem_center k⟩
  apply Infinite.of_injective powers
  intro i j h
  have h' := congrArg (fun x : Subgroup.center Group => (toInteger x.val).toAdd) h
  change (toInteger (dSquare ^ i)).toAdd = (toInteger (dSquare ^ j)).toAdd at h'
  simp only [dSquare, map_zpow, map_pow, toInteger_d, Int.toAdd_zpow, Int.toAdd_pow] at h'
  change (2 : ℤ) * i = 2 * j at h'
  omega

/-- The center quotient of the presented group is isomorphic to the dihedral group of order six. -/
noncomputable def centerQuotientMulEquivDihedral : centerQuotient ≃* DihedralGroup 3 :=
  (QuotientGroup.quotientMulEquivOfEq center_eq_toDihedral_ker).trans
    (QuotientGroup.quotientKerEquivOfSurjective toDihedral toDihedral_surjective)

/-- The dihedral isomorphism sends the class of `a` to the generating rotation. -/
@[simp]
theorem centerQuotientMulEquivDihedral_mk_a :
    centerQuotientMulEquivDihedral (QuotientGroup.mk a) = DihedralGroup.r 1 :=
  toDihedral_a

/-- The dihedral isomorphism sends the class of `d` to the reflection `sr 0`. -/
@[simp]
theorem centerQuotientMulEquivDihedral_mk_d :
    centerQuotientMulEquivDihedral (QuotientGroup.mk d) = DihedralGroup.sr 0 :=
  toDihedral_d

/-- The center quotient and `DihedralGroup 3` have the same cardinality. -/
theorem centerQuotient_natCard_eq_dihedral_natCard :
    Nat.card centerQuotient = Nat.card (DihedralGroup 3) :=
  Nat.card_congr centerQuotientMulEquivDihedral.toEquiv

/-- The center quotient of the order-three inversion presentation is noncyclic. -/
theorem centerQuotient_not_isCyclic : ¬ IsCyclic centerQuotient :=
  fun h => DihedralGroup.not_isCyclic (by decide) (centerQuotientMulEquivDihedral.isCyclic.mp h)

/-- The center quotient has order six and is noncyclic. -/
theorem centerQuotient_natCard_eq_six_and_not_isCyclic :
    Nat.card centerQuotient = 6 ∧ ¬ IsCyclic centerQuotient := by
  refine ⟨?_, centerQuotient_not_isCyclic⟩
  simpa only [DihedralGroup.nat_card] using centerQuotient_natCard_eq_dihedral_natCard

end OrderThreeInversion

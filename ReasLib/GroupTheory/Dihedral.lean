module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Data.ZMod.ValMinAbs

public section

namespace DihedralGroup

/-- If two elements of order two generate a group, it is dihedral of index the order of
their product. The rotation generator maps to that product and the reflection generator maps
to the first involution. Index zero gives the infinite dihedral group. -/
theorem exists_mulEquiv_of_involutions {G : Type*} [Group G] (a b : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2)
    (hgen : Subgroup.closure {a, b} = ⊤) :
    ∃ e : DihedralGroup (orderOf (a * b)) ≃* G, e (r 1) = a * b ∧ e (sr 0) = a := by
  let c := a * b
  have ha₂ : a ^ 2 = 1 := by simpa only [ha] using pow_orderOf_eq_one a
  have hb₂ : b ^ 2 = 1 := by simpa only [hb] using pow_orderOf_eq_one b
  have hainv : a⁻¹ = a := (inv_eq_of_mul_eq_one_right (by simpa [pow_two] using ha₂))
  have hbinv : b⁻¹ = b := (inv_eq_of_mul_eq_one_right (by simpa [pow_two] using hb₂))
  have ha₁ : a ≠ 1 := by intro h; simp [h] at ha
  have hb₁ : b ≠ 1 := by intro h; simp [h] at hb
  have hconj : SemiconjBy a c c⁻¹ := by
    change a * (a * b) = (a * b)⁻¹ * a
    rw [mul_inv_rev, hainv, hbinv, ← mul_assoc a a b, ← pow_two, ha₂, one_mul,
      mul_assoc b a a, ← pow_two, ha₂, mul_one]
  have hnotPow (k : ℤ) : c ^ k ≠ a := by
    intro hk
    have hcomm : c * a = a * c := hk ▸ (Commute.self_zpow (a := c) (n := k)).eq
    have hcInv : c = c⁻¹ := mul_right_cancel (hcomm.trans hconj.eq)
    have hc₂ : c ^ 2 = 1 := by
      calc
        c ^ 2 = c⁻¹ * c := by rw [pow_two, ← hcInv]
        _ = 1 := inv_mul_cancel _
    have hd := orderOf_dvd_of_pow_eq_one hc₂
    have hcOrder : orderOf c = 1 ∨ orderOf c = 2 := by simpa using (Nat.dvd_prime Nat.prime_two).mp hd
    rcases hcOrder with h | h
    · have hc₁ := orderOf_eq_one_iff.mp h
      exact ha₁ (by simpa [hc₁] using hk.symm)
    · have hmod := zpow_mod_orderOf c k
      rw [h] at hmod
      norm_num at hmod
      rcases Int.emod_two_eq_zero_or_one k with hzero | hone
      · rw [hzero, zpow_zero, hk] at hmod
        exact ha₁ hmod.symm
      · rw [hone, zpow_one, hk] at hmod
        exact hb₁ (mul_left_cancel (show a * b = a * 1 by simpa [c] using hmod))
  let rot (i : ZMod (orderOf c)) := c ^ i.valMinAbs
  have hrot (i : ZMod (orderOf c)) (k : ℤ) (hk : (k : ZMod (orderOf c)) = i) :
      rot i = c ^ k := by
    apply zpow_eq_zpow_iff_modEq.mpr
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (i.coe_valMinAbs.trans hk.symm)
  have hrotInj : Function.Injective rot := by
    intro i j hij
    have h := zpow_eq_zpow_iff_modEq.mp hij
    simpa only [ZMod.coe_valMinAbs] using (ZMod.intCast_eq_intCast_iff _ _ _).mpr h
  have hrotAdd (i j : ZMod (orderOf c)) : rot (i + j) = rot i * rot j := by
    rw [hrot (i + j) (i.valMinAbs + j.valMinAbs) (by simp), zpow_add]
  have hrotSub (i j : ZMod (orderOf c)) : rot (i - j) = (rot j)⁻¹ * rot i := by
    rw [hrot (i - j) (-j.valMinAbs + i.valMinAbs) (by simp [sub_eq_add_neg, add_comm]),
      zpow_add, zpow_neg]
  have hflip (i : ZMod (orderOf c)) : rot i * a = a * (rot i)⁻¹ := by
    have h := hconj.zpow_right (-i.valMinAbs)
    simpa [rot] using h.eq.symm
  have hsq : a * a = 1 := by simpa [pow_two] using ha₂
  let f : DihedralGroup (orderOf c) →* G :=
    { toFun := fun x => match x with
        | r i => rot i
        | sr i => a * rot i
      map_one' := by
        change rot 0 = 1
        simpa using hrot 0 0 (by simp)
      map_mul' := by
        intro x y
        cases x <;> cases y
        · simpa only [r_mul_r] using hrotAdd _ _
        · simp only [r_mul_sr]
          rw [hrotSub, ← mul_assoc (rot _) a, hflip, mul_assoc]
        · simp only [sr_mul_r]
          rw [hrotAdd, mul_assoc]
        · simp only [sr_mul_sr]
          rw [hrotSub, mul_assoc a (rot _) (a * rot _), ← mul_assoc (rot _) a, hflip,
            ← mul_assoc, ← mul_assoc a a, hsq, one_mul] }
  have hsep (i j : ZMod (orderOf c)) : rot i ≠ a * rot j := by
    intro h
    apply hnotPow (i.valMinAbs - j.valMinAbs)
    rw [zpow_sub]
    change rot i * (rot j)⁻¹ = a
    rw [h, mul_inv_cancel_right]
  have hfinj : Function.Injective f := by
    intro x y h
    cases x with
    | r i =>
      cases y with
      | r j => exact congrArg r (hrotInj h)
      | sr j => exact (hsep i j h).elim
    | sr i =>
      cases y with
      | r j => exact (hsep j i h.symm).elim
      | sr j => exact congrArg sr (hrotInj (mul_left_cancel h))
  have hfr : f (r 1) = c := by
    change rot 1 = c
    simpa using hrot 1 1 (by simp)
  have hfs : f (sr 0) = a := by
    change a * rot 0 = a
    rw [hrot 0 0 (by simp), zpow_zero, mul_one]
  have hfsurj : Function.Surjective f := by
    apply MonoidHom.range_eq_top.mp
    rw [eq_top_iff, ← hgen, Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨sr 0, hfs⟩
    · refine ⟨(sr 0)⁻¹ * r 1, ?_⟩
      simp only [map_mul, map_inv, hfs, hfr, c, inv_mul_cancel_left]
  exact ⟨MulEquiv.ofBijective f ⟨hfinj, hfsurj⟩, hfr, hfs⟩

end DihedralGroup

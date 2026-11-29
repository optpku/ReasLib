module

public import Mathlib.Data.ZMod.QuotientGroup

public section

namespace ZMod

/-- For a nonzero modulus `n`, the residue of `r` generates the additive group of `ZMod n`
exactly when `r` and `n` are coprime. -/
theorem zmultiples_natCast_eq_top_iff_coprime (n r : ℕ) [NeZero n] :
    AddSubgroup.zmultiples (r : ZMod n) = ⊤ ↔ Nat.Coprime r n := by
  rw [← AddSubgroup.card_eq_iff_eq_top, Nat.card_zmultiples, Nat.card_zmod,
    ZMod.addOrderOf_coe r (NeZero.ne n), Nat.div_eq_self]
  constructor
  · rintro (hn | hgcd)
    · exact False.elim ((NeZero.ne n) hn)
    · rwa [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
  · intro hcop
    right
    simpa [Nat.gcd_comm] using hcop.gcd_eq_one

end ZMod

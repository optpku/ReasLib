module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.IsAlgClosed.Basic

public section

namespace Polynomial

variable {𝕜 : Type*} [Field 𝕜]

/--
If `p.comp q = r * s`, evaluating `q` at a root of `s` in a field extension gives
a root of `p` in that extension.
-/
theorem isRoot_aeval_of_comp_eq_mul
    {K : Type*} [Field K] [Algebra 𝕜 K]
    {p q r s : Polynomial 𝕜} (h : p.comp q = r * s) {α : K}
    (hs : (s.map (algebraMap 𝕜 K)).IsRoot α) :
    ((p.map (algebraMap 𝕜 K)).IsRoot ((Polynomial.aeval α) q)) := by
  rw [IsRoot, eval_map_algebraMap, ← aeval_comp, h, map_mul]
  rw [IsRoot, eval_map_algebraMap] at hs
  rw [hs, mul_zero]

/--
Root multiplicity for a composition over an algebraically closed field.

If `b = q.eval a`, then the multiplicity of `a` as a root of `p.comp q` is the multiplicity of `b`
as a root of `p`, times the multiplicity of `a` as a root of `q - C b`.
-/
theorem rootMultiplicity_comp_eq_mul
    {K : Type*} [Field K] [IsAlgClosed K] (p q : Polynomial K) (a : K) (hp : p ≠ 0) :
    Polynomial.rootMultiplicity a (p.comp q) =
      Polynomial.rootMultiplicity (Polynomial.eval a q) p *
        Polynomial.rootMultiplicity a (q - Polynomial.C (Polynomial.eval a q)) := by
  classical
  by_cases hq : q = Polynomial.C (Polynomial.eval a q)
  · -- Constant substitution makes the composition constant and the inner factor zero.
    rw [hq, Polynomial.comp_C]
    simp
  · let b := Polynomial.eval a q
    have hne (c : K) : q - Polynomial.C c ≠ 0 := by
      intro h
      have hqc := sub_eq_zero.mp h
      have hb : b = c := by simp [b, hqc]
      exact hq (hqc.trans (congrArg Polynomial.C hb.symm))
    have hprod (s : Multiset K) :
        (s.map (fun c => q - Polynomial.C c)).prod ≠ 0 := by
      apply Multiset.prod_ne_zero
      rintro hm
      obtain ⟨c, _, hc⟩ := Multiset.mem_map.mp hm
      exact hne c hc
    -- Only factors indexed by `b = q.eval a` contribute to the multiplicity at `a`.
    have hcount (s : Multiset K) :
        Polynomial.rootMultiplicity a (s.map (fun c => q - Polynomial.C c)).prod =
          s.count b * Polynomial.rootMultiplicity a (q - Polynomial.C b) := by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons c s ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons]
        rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (hne c) (hprod s)), ih]
        by_cases hc : c = b
        · subst c
          simp [Nat.add_mul, Nat.add_comm]
        · have hnot : ¬ (q - Polynomial.C c).IsRoot a := by
            intro hcroot
            have hbc : b - c = 0 := by
              simpa [Polynomial.IsRoot, b] using hcroot
            exact hc (sub_eq_zero.mp hbc).symm
          rw [Polynomial.rootMultiplicity_eq_zero hnot, zero_add]
          simp [Ne.symm hc]
    -- Substitute `q` into the factorization of `p` into linear factors.
    have hfac :
        p.comp q =
          Polynomial.C p.leadingCoeff * (p.roots.map fun c => q - Polynomial.C c).prod := by
      calc
        p.comp q = q.compRingHom p := rfl
        _ = q.compRingHom (Polynomial.C p.leadingCoeff *
            (p.roots.map fun c => Polynomial.X - Polynomial.C c).prod) :=
          congrArg q.compRingHom
            (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
              (p := p) IsAlgClosed.card_roots_eq_natDegree).symm
        _ = _ := by
          rw [map_mul, map_multiset_prod, Multiset.map_map]
          simp [Polynomial.sub_comp]
    have hC : Polynomial.C p.leadingCoeff ≠ 0 :=
      Polynomial.C_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)
    rw [hfac, Polynomial.rootMultiplicity_mul (mul_ne_zero hC (hprod p.roots)),
      Polynomial.rootMultiplicity_C, zero_add, hcount, Polynomial.count_roots]

/--
For `q : K[X]`, the multiplicity of `a` as a root of `q - C (q.eval a)` is `1` iff the derivative
does not vanish at `a`.
-/
theorem rootMultiplicity_sub_C_eval_eq_one_iff
    {K : Type*} [Field K] (q : Polynomial K) (a : K) :
    Polynomial.rootMultiplicity a (q - Polynomial.C (Polynomial.eval a q)) = 1 ↔
      ¬ (q.derivative.IsRoot a) := by
  let r := q - Polynomial.C (Polynomial.eval a q)
  have hd : r.derivative = q.derivative := by simp [r]
  change Polynomial.rootMultiplicity a r = 1 ↔ ¬ q.derivative.IsRoot a
  rw [← hd]
  by_cases hr : r = 0
  · simp [hr]
  · have hroot : r.IsRoot a := by simp [r, Polynomial.IsRoot]
    have hpos := (Polynomial.rootMultiplicity_pos hr).mpr hroot
    have hlt : 1 < Polynomial.rootMultiplicity a r ↔ r.derivative.IsRoot a :=
      (Polynomial.one_lt_rootMultiplicity_iff_isRoot hr).trans (and_iff_right hroot)
    rw [← hlt]
    omega

end Polynomial

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Roots of split products and polynomial compositions

For an indexed product of linear factors, the roots are the given family
with its multiplicities, including when distinct indices give the same root.

If a polynomial composition `p.comp q` factors as `r * s`, applying `q` to a root
of `s` in a field extension gives a root of `p` there. Over an algebraically closed
field, the multiplicity at `a` of a composition with nonzero outer polynomial `p`
is the multiplicity of `q(a)` in `p` times the multiplicity of `a` in `q - C (q(a))`.

The latter multiplicity is one exactly when `q'` is nonzero at `a`. The module also
shows that a nonzero derivative of a lower-degree polynomial cannot vanish at a
root of an irreducible polynomial in the algebraic closure.
-/

public section

namespace Polynomial

section Products

variable {R ι : Type*} [CommRing R] [IsDomain R]

/-- Roots of a product of powers of linear factors, counted with multiplicity.
Different indices may describe the same root. -/
theorem roots_prod_X_sub_C_pow (s : Finset ι) (a : ι → R) (m : ι → ℕ) :
    (∏ i ∈ s, (X - C (a i)) ^ m i).roots = s.val.bind fun i => m i • ({a i} : Multiset R) := by
  rw [roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _))]
  simp only [roots_pow, roots_X_sub_C]

/-- Indexed version of `roots_prod_X_sub_C` with no injectivity assumption. -/
theorem roots_prod_X_sub_C_map (s : Finset ι) (a : ι → R) :
    (∏ i ∈ s, (X - C (a i))).roots = s.val.map a := by
  simpa only [pow_one, one_smul, Multiset.bind_singleton] using
    roots_prod_X_sub_C_pow s a (fun _ => 1)

end Products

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

/--
If `P` is irreducible and `Q` has smaller degree, then the nonzero derivative of `Q`
does not vanish at any root of `P` in the algebraic closure.
-/
theorem not_isRoot_map_derivative_of_irreducible_of_natDegree_lt
    (P Q : Polynomial 𝕜) (hP : Irreducible P) (hdeg : Q.natDegree < P.natDegree)
    (hQ' : Q.derivative ≠ 0) :
    ∀ α : AlgebraicClosure 𝕜,
      (P.map (algebraMap 𝕜 (AlgebraicClosure 𝕜))).IsRoot α →
        ¬ ((Q.derivative.map (algebraMap 𝕜 (AlgebraicClosure 𝕜))).IsRoot α) := by
  intro α hPα hQα
  have hcop : IsCoprime P Q.derivative := by
    by_contra h
    have hdvd := hP.dvd_iff_not_isCoprime.mpr h
    have hle := natDegree_le_of_dvd hdvd hQ'
    have hderiv : Q.derivative.natDegree ≤ Q.natDegree :=
      (natDegree_derivative_le Q).trans (Nat.sub_le _ _)
    exact (not_lt_of_ge (hle.trans hderiv)) hdeg
  rw [IsRoot, eval_map_algebraMap] at hPα hQα
  exact (aeval_ne_zero_of_isCoprime hcop α).elim (fun h => h hPα) (fun h => h hQα)

end Polynomial

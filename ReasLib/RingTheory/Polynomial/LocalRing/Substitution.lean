/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Liang Xiao, Haochen Ju, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Polynomial.Roots
public import ReasLib.RingTheory.Polynomial.LocalRing
public import ReasLib.RingTheory.Polynomial.Quotient
public import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Lifting isomorphisms of polynomial quotients by substitution

A residue field isomorphism between quotients by irreducible polynomials `P₁`
and `P₂` can be represented by an automorphism on coefficients followed by
substitution by a reduced polynomial `Q`. For exponents greater than one, the
induced map on the power quotients is an isomorphism precisely when the cofactor
of `P₂` in the substituted image of `P₁` is coprime to `P₂`. Comparing root
multiplicities along the bijection induced by `Q` in the algebraic closure
identifies this condition with `Q.derivative ≠ 0`.

The same derivative test, applied to the reduction of the image of `X` modulo
`P₂`, gives isomorphisms at every positive exponent from an isomorphism at one
positive exponent that stabilizes the base field.

## References

* Mohamad Maassarani, [*On Some Local Rings*](https://arxiv.org/abs/2512.19197),
  Section 2.
-/

public section

namespace Polynomial

variable {𝕜 : Type*} [Field 𝕜]

/--
Suppose `fX P₁ = Sf * P₂` with `P₁` and `P₂` irreducible. If the specified map induced
by `fX` on the quotients by their `n`th powers is an isomorphism for `n > 1`,
then `Sf` is coprime to `P₂`.
-/
theorem isCoprime_of_exists_ringEquiv_quotientMap_pow
    (P₁ P₂ : Polynomial 𝕜) (hP₁ : Irreducible P₁) (hP₂ : Irreducible P₂)
    (fX : Polynomial 𝕜 →+* Polynomial 𝕜)
    (Sf : Polynomial 𝕜) (hSf : fX P₁ = Sf * P₂)
    (n : ℕ) (hn : 1 < n)
    (hIJn :
      (Ideal.span ({P₁ ^ n} : Set (Polynomial 𝕜)) : Ideal (Polynomial 𝕜)) ≤
        Ideal.comap fX (Ideal.span ({P₂ ^ n} : Set (Polynomial 𝕜)))) :
    (∃ e :
          (Polynomial 𝕜 ⧸ Ideal.span ({P₁ ^ n} : Set (Polynomial 𝕜))) ≃+*
            (Polynomial 𝕜 ⧸ Ideal.span ({P₂ ^ n} : Set (Polynomial 𝕜))),
        e.toRingHom =
          Ideal.quotientMap (I := Ideal.span ({P₁ ^ n} : Set (Polynomial 𝕜)))
            (Ideal.span ({P₂ ^ n} : Set (Polynomial 𝕜))) fX hIJn) →
      IsCoprime Sf P₂ := by
  rintro ⟨e, he⟩
  by_contra hcop
  have hdvd : P₂ ∣ Sf :=
    hP₂.dvd_iff_not_isCoprime.mpr (fun h => hcop h.symm)
  obtain ⟨S, hS⟩ := hdvd
  have hsq : P₂ ^ 2 ∣ fX P₁ := by
    refine ⟨S, ?_⟩
    rw [hSf, hS, pow_two]
    ac_rfl
  have hle : n ≤ 2 * (n - 1) := by omega
  have hpow : P₂ ^ n ∣ fX (P₁ ^ (n - 1)) := by
    rw [map_pow]
    exact (pow_dvd_pow P₂ hle).trans (by
      rw [pow_mul]
      exact pow_dvd_pow_of_dvd hsq (n - 1))
  -- The extra divisibility by `P₂` puts the nonzero class of `P₁ ^ (n - 1)` in the kernel.
  have hzero : e (Ideal.Quotient.mk _ (P₁ ^ (n - 1))) = 0 := by
    change e.toRingHom (Ideal.Quotient.mk _ (P₁ ^ (n - 1))) = 0
    rw [he, Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact hpow
  have hmem : P₁ ^ (n - 1) ∈ Ideal.span ({P₁ ^ n} : Set (Polynomial 𝕜)) :=
    Ideal.Quotient.eq_zero_iff_mem.mp (e.injective (hzero.trans e.map_zero.symm))
  have hle' := (pow_dvd_pow_iff hP₁.ne_zero hP₁.not_isUnit).mp
    (Ideal.mem_span_singleton.mp hmem)
  omega

/--
Let `f` be a ring isomorphism between the quotients by irreducible polynomials `P₁` and
`P₂`, stabilizing the base field via `σ_f`. For a lift `fX` given by coefficient twist
and substitution by `Qf` with `fX P₁ = Sf * P₂`, the specified induced map on the
quotients by the `n`th powers is an isomorphism if and only if `Sf` is coprime to `P₂`,
where `n > 1`.
-/
theorem isCoprime_iff_exists_ringEquiv_quotientMap_pow
    (P₁ P₂ : Polynomial 𝕜) (hP₁ : Irreducible P₁) (hP₂ : Irreducible P₂)
    (f :
      (Polynomial 𝕜 ⧸ Ideal.span ({P₁} : Set (Polynomial 𝕜))) ≃+*
        (Polynomial 𝕜 ⧸ Ideal.span ({P₂} : Set (Polynomial 𝕜))))
    (σ_f : 𝕜 ≃+* 𝕜)
    (hf :
      SomeLocalRings.RingHom.StabilizesBaseFieldWith (𝕜 := 𝕜)
        (A := Polynomial 𝕜 ⧸ Ideal.span ({P₁} : Set (Polynomial 𝕜)))
        (B := Polynomial 𝕜 ⧸ Ideal.span ({P₂} : Set (Polynomial 𝕜))) f.toRingHom σ_f)
    (σX : Polynomial 𝕜 ≃+* Polynomial 𝕜)
    (hσX :
      σX Polynomial.X = Polynomial.X ∧
        SomeLocalRings.RingHom.StabilizesBaseFieldWith (𝕜 := 𝕜) (A := Polynomial 𝕜) (B := Polynomial 𝕜)
          σX.toRingHom σ_f)
    (Qf : Polynomial 𝕜) (hQf : Qf.natDegree < P₁.natDegree ∧ 1 ≤ Qf.natDegree)
    (fX : Polynomial 𝕜 →+* Polynomial 𝕜) (hfX_X : fX Polynomial.X = Qf)
    (hfX :
      SomeLocalRings.RingHom.StabilizesBaseFieldWith (𝕜 := 𝕜) (A := Polynomial 𝕜) (B := Polynomial 𝕜) fX σ_f)
    (hfX_def : ∀ P : Polynomial 𝕜, fX P = (σX P).comp Qf)
    (hIJ :
      (Ideal.span ({P₁} : Set (Polynomial 𝕜)) : Ideal (Polynomial 𝕜)) ≤
        Ideal.comap fX (Ideal.span ({P₂} : Set (Polynomial 𝕜))))
    (hf_ind :
      Ideal.quotientMap (I := Ideal.span ({P₁} : Set (Polynomial 𝕜)))
          (Ideal.span ({P₂} : Set (Polynomial 𝕜))) fX hIJ =
        f.toRingHom)
    (Sf : Polynomial 𝕜) (hSf : (σX P₁).comp Qf = Sf * P₂)
    (n : ℕ) (hn : 1 < n)
    (hIJn :
      (Ideal.span ({P₁ ^ n} : Set (Polynomial 𝕜)) : Ideal (Polynomial 𝕜)) ≤
        Ideal.comap fX (Ideal.span ({P₂ ^ n} : Set (Polynomial 𝕜)))) :
    IsCoprime Sf P₂ ↔
      ∃ e :
          (Polynomial 𝕜 ⧸ Ideal.span ({P₁ ^ n} : Set (Polynomial 𝕜))) ≃+*
            (Polynomial 𝕜 ⧸ Ideal.span ({P₂ ^ n} : Set (Polynomial 𝕜))),
        e.toRingHom =
          Ideal.quotientMap (I := Ideal.span ({P₁ ^ n} : Set (Polynomial 𝕜)))
            (Ideal.span ({P₂ ^ n} : Set (Polynomial 𝕜))) fX hIJn := by
  have _ := hσX
  have _ := hQf
  have _ := hfX_X
  have hfXP₁ : fX P₁ = Sf * P₂ := (hfX_def P₁).trans hSf
  exact ⟨SomeLocalRings.prop2_5_exists_ringEquiv_of_isCoprime P₁ P₂ hP₁ hP₂ f σ_f hf
      fX hfX hIJ hf_ind Sf hfXP₁ n hIJn,
    isCoprime_of_exists_ringEquiv_quotientMap_pow P₁ P₂ hP₁ hP₂ fX Sf hfXP₁ n hn hIJn⟩

/--
Let `f` be a ring isomorphism between the quotients by irreducible polynomials `P₁` and
`P₂`, stabilizing the base field via `σ_f`. Let `σX` be the lift of `σ_f` fixing `X`, and
suppose `(σX P₁).comp Qf = Sf * P₂`. Evaluation of `Qf` sends roots of `P₂` in any field
extension to roots of `σX P₁` and gives a bijection on those root sets in the algebraic closure.
-/
theorem isRoot_and_exists_rootEquiv_of_quotientRingEquiv
    (P₁ P₂ : Polynomial 𝕜) (hP₁ : Irreducible P₁) (hP₂ : Irreducible P₂)
    (f :
      (Polynomial 𝕜 ⧸ Ideal.span ({P₁} : Set (Polynomial 𝕜))) ≃+*
        (Polynomial 𝕜 ⧸ Ideal.span ({P₂} : Set (Polynomial 𝕜))))
    (σ_f : 𝕜 ≃+* 𝕜)
    (hf :
      SomeLocalRings.RingHom.StabilizesBaseFieldWith (𝕜 := 𝕜)
        (A := Polynomial 𝕜 ⧸ Ideal.span ({P₁} : Set (Polynomial 𝕜)))
        (B := Polynomial 𝕜 ⧸ Ideal.span ({P₂} : Set (Polynomial 𝕜))) f.toRingHom σ_f)
    (σX : Polynomial 𝕜 ≃+* Polynomial 𝕜)
    (hσX :
      σX Polynomial.X = Polynomial.X ∧
        SomeLocalRings.RingHom.StabilizesBaseFieldWith (𝕜 := 𝕜) (A := Polynomial 𝕜) (B := Polynomial 𝕜)
          σX.toRingHom σ_f)
    (Qf Sf : Polynomial 𝕜) (hSf : (σX P₁).comp Qf = Sf * P₂) :
    (∀ {K : Type*} [Field K] [Algebra 𝕜 K] {α : K},
        (P₂.map (algebraMap 𝕜 K)).IsRoot α →
          ((σX P₁).map (algebraMap 𝕜 K)).IsRoot ((Polynomial.aeval α) Qf)) ∧
      ∃ e :
          {α : AlgebraicClosure 𝕜 // (P₂.map (algebraMap 𝕜 (AlgebraicClosure 𝕜))).IsRoot α} ≃
            {β : AlgebraicClosure 𝕜 //
                ((σX P₁).map (algebraMap 𝕜 (AlgebraicClosure 𝕜))).IsRoot β},
        ∀ a, (e a).1 = ((Polynomial.aeval a.1) Qf) := by
  classical
  refine ⟨fun hα => isRoot_aeval_of_comp_eq_mul hSf hα, ?_⟩
  let I1 : Ideal (Polynomial 𝕜) := Ideal.span ({σX P₁} : Set (Polynomial 𝕜))
  let I2 : Ideal (Polynomial 𝕜) := Ideal.span ({P₂} : Set (Polynomial 𝕜))
  let compQ : Polynomial 𝕜 →+* Polynomial 𝕜 := Polynomial.compRingHom Qf
  have hIJ : I1 ≤ Ideal.comap compQ I2 := by
    apply (Ideal.span_singleton_le_iff_mem (I := Ideal.comap compQ I2)).mpr
    change (σX P₁).comp Qf ∈ I2
    exact Ideal.mem_span_singleton.mpr ⟨Sf, hSf.trans (mul_comm _ _)⟩
  have hP₁σ : Irreducible (σX P₁) := hP₁.map σX
  have hI1 : I1.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hP₁σ
  have hI2 : I2 ≠ ⊤ := fun h => hP₂.not_isUnit (Ideal.span_singleton_eq_top.mp h)
  let mk₁ : Polynomial 𝕜 →+* (Polynomial 𝕜 ⧸ I1) := Ideal.Quotient.mk I1
  let mk₂ : Polynomial 𝕜 →+* (Polynomial 𝕜 ⧸ I2) := Ideal.Quotient.mk I2
  let ψ : (Polynomial 𝕜 ⧸ I1) →+* (Polynomial 𝕜 ⧸ I2) :=
    Ideal.quotientMap (I := I1) I2 compQ hIJ
  -- Substitution fixes the constant polynomials, so the quotient map fixes the base field.
  have hψ : SomeLocalRings.RingHom.StabilizesBaseFieldWith ψ (RingEquiv.refl 𝕜) := by
    intro a
    change mk₂ ((Polynomial.C a).comp Qf) = mk₂ (Polynomial.C a)
    rw [Polynomial.C_comp]
  have hinj : Function.Injective ψ :=
    Ideal.quotientMap_injective' ((hI1.eq_of_le (Ideal.comap_ne_top compQ hI2) hIJ).ge)
  have hfinite₁ : FiniteDimensional 𝕜 (Polynomial 𝕜 ⧸ I1) :=
    finiteDimensional_quotient_span_of_ne_zero (σX P₁) hP₁σ.ne_zero
  have hfinite₂ : FiniteDimensional 𝕜 (Polynomial 𝕜 ⧸ I2) :=
    finiteDimensional_quotient_span_of_ne_zero P₂ hP₂.ne_zero
  have hσX_eq : σX = Polynomial.mapEquiv σ_f :=
    SomeLocalRings.polynomialRingEquiv_eq_mapEquiv_of_fix_X_of_stabilizesBaseFieldWith
      σ_f σX hσX.1 hσX.2
  have hdeg₁₂ : P₁.natDegree = P₂.natDegree :=
    SomeLocalRings.prop2_4_natDegree_eq P₁ P₂ hP₁ hP₂ f σ_f hf
  have hfinrank : Module.finrank 𝕜 (Polynomial 𝕜 ⧸ I1) =
      Module.finrank 𝕜 (Polynomial 𝕜 ⧸ I2) := by
    simp [I1, I2, finrank_quotient_span_eq_natDegree, hσX_eq, Polynomial.mapEquiv_apply, hdeg₁₂]
  obtain ⟨eQ, heQ⟩ :=
    @SomeLocalRings.exists_ringEquiv_of_injective_of_finrank_eq 𝕜 _ _ _ _ _ _ _
      hfinite₁ hfinite₂ ψ (RingEquiv.refl 𝕜) hψ hinj hfinrank
  -- A representative of the inverse image of `X` determines the inverse substitution.
  obtain ⟨R, hR⟩ := Ideal.Quotient.mk_surjective (I := I1) (eQ.symm (mk₂ Polynomial.X))
  have heQ_mk (P : Polynomial 𝕜) : eQ (mk₁ P) = mk₂ (P.comp Qf) :=
    DFunLike.congr_fun heQ (mk₁ P)
  have hsymm_mk (P : Polynomial 𝕜) : eQ.symm (mk₂ P) = mk₁ (P.comp R) := by
    have hhom : eQ.symm.toRingHom.comp mk₂ = mk₁.comp (Polynomial.compRingHom R) := by
      apply Polynomial.ringHom_ext
      · intro a
        change eQ.symm (mk₂ (Polynomial.C a)) = mk₁ ((Polynomial.C a).comp R)
        rw [Polynomial.C_comp]
        apply eQ.injective
        rw [eQ.apply_symm_apply, heQ_mk, Polynomial.C_comp]
      · change eQ.symm (mk₂ Polynomial.X) = mk₁ (Polynomial.X.comp R)
        simpa using hR.symm
    exact DFunLike.congr_fun hhom P
  -- The two substitutions compose to `X` modulo their respective generators.
  have hRcomp_mk : mk₂ (R.comp Qf) = mk₂ Polynomial.X := by
    rw [← heQ_mk, hR, eQ.apply_symm_apply]
  have hQcomp_mk : mk₁ (Qf.comp R) = mk₁ Polynomial.X := by
    have hXQ : eQ (mk₁ Polynomial.X) = mk₂ Qf := by simpa using heQ_mk Polynomial.X
    rw [← hsymm_mk, ← hXQ, eQ.symm_apply_apply]
  have hP₂comp : P₂.comp R ∈ I1 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change mk₁ (P₂.comp R) = 0
    have hmk₂ : mk₂ P₂ = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton P₂))
    rw [← hsymm_mk, hmk₂, map_zero]
  obtain ⟨T, hT⟩ := Ideal.mem_span_singleton.mp hP₂comp
  let g :
      {α : AlgebraicClosure 𝕜 // (P₂.map (algebraMap 𝕜 (AlgebraicClosure 𝕜))).IsRoot α} →
      {β : AlgebraicClosure 𝕜 // ((σX P₁).map (algebraMap 𝕜 (AlgebraicClosure 𝕜))).IsRoot β} :=
    fun a => ⟨Polynomial.aeval a.1 Qf, isRoot_aeval_of_comp_eq_mul hSf a.2⟩
  let h :
      {β : AlgebraicClosure 𝕜 // ((σX P₁).map (algebraMap 𝕜 (AlgebraicClosure 𝕜))).IsRoot β} →
      {α : AlgebraicClosure 𝕜 // (P₂.map (algebraMap 𝕜 (AlgebraicClosure 𝕜))).IsRoot α} :=
    fun b => ⟨Polynomial.aeval b.1 R,
      isRoot_aeval_of_comp_eq_mul (hT.trans (mul_comm _ _)) b.2⟩
  have h_eval {P u v : Polynomial 𝕜} {a : AlgebraicClosure 𝕜}
      (hm : Ideal.Quotient.mk (Ideal.span {P}) u = Ideal.Quotient.mk (Ideal.span {P}) v)
      (ha : (P.map (algebraMap 𝕜 (AlgebraicClosure 𝕜))).IsRoot a) :
      Polynomial.aeval a u = Polynomial.aeval a v := by
    obtain ⟨S, hS⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hm)
    rw [IsRoot, eval_map_algebraMap] at ha
    apply sub_eq_zero.mp
    rw [← map_sub, hS, map_mul, ha, zero_mul]
  refine ⟨Equiv.mk g h ?_ ?_, fun _ => rfl⟩
  · intro a
    apply Subtype.ext
    change Polynomial.aeval (Polynomial.aeval a.1 Qf) R = a.1
    rw [← Polynomial.aeval_comp]
    simpa using h_eval hRcomp_mk a.2
  · intro b
    apply Subtype.ext
    change Polynomial.aeval (Polynomial.aeval b.1 R) Qf = b.1
    rw [← Polynomial.aeval_comp]
    simpa using h_eval hQcomp_mk b.2

/--
Let `f` be a ring isomorphism between the quotients by irreducible polynomials `P₁` and
`P₂`, acting on the base field by `σ_f`. Let `σX` act on the coefficients by `σ_f` and fix
`X`. If `Qf` has degree strictly less than `P₁` and `(σX P₁).comp Qf = Sf * P₂`, then
the cofactor `Sf` is coprime to `P₂` exactly when the formal derivative of `Qf` is nonzero.
-/
theorem isCoprime_iff_derivative_ne_zero_of_quotientRingEquiv
    (P₁ P₂ : Polynomial 𝕜) (hP₁ : Irreducible P₁) (hP₂ : Irreducible P₂)
    (f :
      (Polynomial 𝕜 ⧸ Ideal.span ({P₁} : Set (Polynomial 𝕜))) ≃+*
        (Polynomial 𝕜 ⧸ Ideal.span ({P₂} : Set (Polynomial 𝕜))))
    (σ_f : 𝕜 ≃+* 𝕜)
    (hf :
      SomeLocalRings.RingHom.StabilizesBaseFieldWith (𝕜 := 𝕜)
        (A := Polynomial 𝕜 ⧸ Ideal.span ({P₁} : Set (Polynomial 𝕜)))
        (B := Polynomial 𝕜 ⧸ Ideal.span ({P₂} : Set (Polynomial 𝕜))) f.toRingHom σ_f)
    (σX : Polynomial 𝕜 ≃+* Polynomial 𝕜)
    (hσX :
      σX Polynomial.X = Polynomial.X ∧
        SomeLocalRings.RingHom.StabilizesBaseFieldWith (𝕜 := 𝕜) (A := Polynomial 𝕜) (B := Polynomial 𝕜)
          σX.toRingHom σ_f)
    (Qf Sf : Polynomial 𝕜) (hQfdeg : Qf.natDegree < P₁.natDegree)
    (hSf : (σX P₁).comp Qf = Sf * P₂) :
    IsCoprime Sf P₂ ↔ Qf.derivative ≠ 0 := by
  classical
  let K := AlgebraicClosure 𝕜
  let i : 𝕜 →+* K := algebraMap 𝕜 K
  let p : Polynomial K := (σX P₁).map i
  let P : Polynomial K := P₂.map i
  let s : Polynomial K := Sf.map i
  let q : Polynomial K := Qf.map i
  have hp0 : p ≠ 0 := Polynomial.map_ne_zero (by
    intro h
    exact hP₁.ne_zero (σX.injective (h.trans σX.map_zero.symm)))
  have hP0 : P ≠ 0 := Polynomial.map_ne_zero hP₂.ne_zero
  have hcompK : p.comp q = s * P := by
    simpa only [p, q, s, P, Polynomial.map_comp, Polynomial.map_mul] using
      congrArg (Polynomial.map i) hSf
  have hdeg₁₂ : P₁.natDegree = P₂.natDegree :=
    SomeLocalRings.prop2_4_natDegree_eq P₁ P₂ hP₁ hP₂ f σ_f hf
  have hσX_eq : σX = Polynomial.mapEquiv σ_f :=
    SomeLocalRings.polynomialRingEquiv_eq_mapEquiv_of_fix_X_of_stabilizesBaseFieldWith
      σ_f σX hσX.1 hσX.2
  have hdegqP : Qf.natDegree < P₂.natDegree := by
    rwa [← hdeg₁₂]
  have hPdegree : P.natDegree = P₂.natDegree :=
    Polynomial.natDegree_map_eq_of_injective i.injective P₂
  have hPpos : 0 < P.natDegree := by
    rw [hPdegree]
    exact (Nat.zero_le _).trans_lt hdegqP
  have hdegpP : p.natDegree = P.natDegree := by
    simp only [p, hPdegree, hσX_eq, Polynomial.mapEquiv_apply, Polynomial.natDegree_map, hdeg₁₂]
  obtain ⟨e, he⟩ :=
    (Polynomial.isRoot_and_exists_rootEquiv_of_quotientRingEquiv.{_, 0}
      P₁ P₂ hP₁ hP₂ f σ_f hf σX hσX Qf Sf hSf).2
  have hPmem (a : K) : a ∈ P.roots.toFinset ↔ P.IsRoot a :=
    Multiset.mem_toFinset.trans (Polynomial.mem_roots hP0)
  have hpmem (b : K) : b ∈ p.roots.toFinset ↔ p.IsRoot b :=
    Multiset.mem_toFinset.trans (Polynomial.mem_roots hp0)
  have sumMultiplicity (r : Polynomial K) :
      (∑ a ∈ r.roots.toFinset, r.rootMultiplicity a) = r.natDegree := by
    simp only [← Polynomial.count_roots, Multiset.toFinset_sum_count_eq,
      IsAlgClosed.card_roots_eq_natDegree]
  -- Reindex the multiplicity sum along evaluation of the substitution on the root sets.
  have hsumEval :
      (∑ a ∈ P.roots.toFinset, p.rootMultiplicity (q.eval a)) = P.natDegree := by
    rw [← hdegpP, ← sumMultiplicity p]
    refine Finset.sum_bij'
      (fun a ha => (e ⟨a, (hPmem a).mp ha⟩).1)
      (fun b hb => (e.symm ⟨b, (hpmem b).mp hb⟩).1) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      exact (hpmem _).mpr (e ⟨a, (hPmem a).mp ha⟩).2
    · intro b hb
      exact (hPmem _).mpr (e.symm ⟨b, (hpmem b).mp hb⟩).2
    · intro a ha
      exact congrArg Subtype.val (e.symm_apply_apply ⟨a, (hPmem a).mp ha⟩)
    · intro b hb
      exact congrArg Subtype.val (e.apply_symm_apply ⟨b, (hpmem b).mp hb⟩)
    · intro a ha
      have hEval := he ⟨a, (hPmem a).mp ha⟩
      rw [← Polynomial.eval_map_algebraMap] at hEval
      exact congrArg (fun b => p.rootMultiplicity b) hEval.symm
  have hmult (hsP : s * P ≠ 0) (a : K) :
      p.rootMultiplicity (q.eval a) * (q - C (q.eval a)).rootMultiplicity a =
        s.rootMultiplicity a + P.rootMultiplicity a := by
    rw [← rootMultiplicity_comp_eq_mul p q a hp0, hcompK, rootMultiplicity_mul hsP]
  constructor
  · intro hcop
    have hcopK : IsCoprime s P := hcop.map (Polynomial.mapRingHom i)
    have hs0 : s ≠ 0 := by
      intro hs
      rw [hs, isCoprime_zero_left] at hcopK
      exact not_isUnit_of_natDegree_pos P hPpos hcopK
    by_contra! hQ'
    have hqder : q.derivative = 0 := by
      simp [q, Polynomial.derivative_map, hQ']
    have hpoint (a : K) (ha : a ∈ P.roots.toFinset) :
        2 * p.rootMultiplicity (q.eval a) ≤ P.rootMultiplicity a := by
      have hPa := (hPmem a).mp ha
      have hsa : ¬ s.IsRoot a := by
        have h := aeval_ne_zero_of_isCoprime hcopK a
        simp only [Polynomial.coe_aeval_eq_eval] at h
        exact fun hs => h.elim (fun hn => hn hs) (fun hn => hn hPa)
      have hEq := hmult (mul_ne_zero hs0 hP0) a
      rw [rootMultiplicity_eq_zero hsa, zero_add] at hEq
      have hpos : 0 < P.rootMultiplicity a := (rootMultiplicity_pos hP0).mpr hPa
      have hinnerPos : 0 < (q - C (q.eval a)).rootMultiplicity a := by
        by_contra h
        rw [Nat.eq_zero_of_not_pos h, mul_zero] at hEq
        exact hpos.ne hEq
      have hinnerNe : (q - C (q.eval a)).rootMultiplicity a ≠ 1 := by
        intro h
        exact (rootMultiplicity_sub_C_eval_eq_one_iff q a).mp h (by simp [hqder, IsRoot])
      have hinner : 2 ≤ (q - C (q.eval a)).rootMultiplicity a := by omega
      rw [← hEq, Nat.mul_comm 2]
      exact Nat.mul_le_mul_left _ hinner
    have hsum := Finset.sum_le_sum hpoint
    rw [← Finset.mul_sum, hsumEval, sumMultiplicity P] at hsum
    omega
  · intro hQ'
    have hqder : q.derivative ≠ 0 := by
      rw [show q = Qf.map i from rfl, Polynomial.derivative_map]
      exact Polynomial.map_ne_zero hQ'
    have hsP : s * P ≠ 0 := by
      rw [← hcompK]
      intro hz
      rcases Polynomial.comp_eq_zero_iff.mp hz with hp | ⟨_, hq⟩
      · exact hp0 hp
      · exact hqder (by rw [hq, Polynomial.derivative_C])
    have hpoint (a : K) (ha : a ∈ P.roots.toFinset) :
        p.rootMultiplicity (q.eval a) = s.rootMultiplicity a + P.rootMultiplicity a := by
      have hnot : ¬ (Qf.derivative.map i).IsRoot a :=
        not_isRoot_map_derivative_of_irreducible_of_natDegree_lt
          P₂ Qf hP₂ hdegqP hQ' a ((hPmem a).mp ha)
      have hsimple := (rootMultiplicity_sub_C_eval_eq_one_iff q a).mpr (by
        change ¬ (Qf.map i).derivative.IsRoot a
        rw [Polynomial.derivative_map]
        exact hnot)
      simpa only [hsimple, mul_one] using hmult hsP a
    have hsum := Finset.sum_congr rfl hpoint
    rw [hsumEval, Finset.sum_add_distrib, sumMultiplicity P] at hsum
    have hsumZero : (∑ a ∈ P.roots.toFinset, s.rootMultiplicity a) = 0 := by omega
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed 𝕜 K Sf P₂).mpr
    intro a
    by_cases ha : P.IsRoot a
    · left
      intro hs
      have hsroot : s.IsRoot a := by
        rwa [IsRoot, show s = Sf.map (algebraMap 𝕜 K) from rfl, eval_map_algebraMap]
      have hpos := (rootMultiplicity_pos (left_ne_zero_of_mul hsP)).mpr hsroot
      have hle : s.rootMultiplicity a ≤ ∑ b ∈ P.roots.toFinset, s.rootMultiplicity b :=
        Finset.single_le_sum (fun b _ => Nat.zero_le (s.rootMultiplicity b)) ((hPmem a).mpr ha)
      omega
    · right
      simpa only [P, i, IsRoot, eval_map_algebraMap] using ha

/--
If `fX` stabilizes the base field via `σ_f`, then its induced map on the quotients
by `P₁ ^ n` and `P₂ ^ n`, defined by the given ideal containment, also stabilizes
the base field via `σ_f`.
-/
theorem stabilizesBaseFieldWith_quotientMap_pow
    (P₁ P₂ : Polynomial 𝕜) (n : ℕ) (fX : Polynomial 𝕜 →+* Polynomial 𝕜) (σ_f : 𝕜 ≃+* 𝕜)
    (hfX :
      SomeLocalRings.RingHom.StabilizesBaseFieldWith (𝕜 := 𝕜) (A := Polynomial 𝕜) (B := Polynomial 𝕜) fX σ_f)
    (hIJn :
      (Ideal.span ({P₁ ^ n} : Set (Polynomial 𝕜)) : Ideal (Polynomial 𝕜)) ≤
        Ideal.comap fX (Ideal.span ({P₂ ^ n} : Set (Polynomial 𝕜)))) :
    SomeLocalRings.RingHom.StabilizesBaseFieldWith (𝕜 := 𝕜)
      (A := Polynomial 𝕜 ⧸ Ideal.span ({P₁ ^ n} : Set (Polynomial 𝕜)))
      (B := Polynomial 𝕜 ⧸ Ideal.span ({P₂ ^ n} : Set (Polynomial 𝕜)))
      (Ideal.quotientMap (I := Ideal.span ({P₁ ^ n} : Set (Polynomial 𝕜)))
        (Ideal.span ({P₂ ^ n} : Set (Polynomial 𝕜))) fX hIJn)
      σ_f := by
  intro a
  rw [Ideal.quotientMap_algebraMap, hfX a, Ideal.Quotient.mk_algebraMap]

set_option maxHeartbeats 800000 in
/--
Let a ring equivalence between quotients by irreducible polynomials stabilize the base field
via `σ_f`. Suppose it is induced by coefficient twist and substitution by `Qf`, with
`1 ≤ Qf.natDegree < P₁.natDegree` and with the given cofactor equation. For `n > 1`,
the specified quotient map on the `n`th powers is a ring equivalence stabilizing the base
field via `σ_f` if and only if the formal derivative of `Qf` is nonzero.
-/
theorem exists_stabilized_ringEquiv_quotientMap_pow_iff_derivative_ne_zero
    (P₁ P₂ : Polynomial 𝕜) (hP₁ : Irreducible P₁) (hP₂ : Irreducible P₂)
    (f :
      (Polynomial 𝕜 ⧸ Ideal.span ({P₁} : Set (Polynomial 𝕜))) ≃+*
        (Polynomial 𝕜 ⧸ Ideal.span ({P₂} : Set (Polynomial 𝕜))))
    (σ_f : 𝕜 ≃+* 𝕜)
    (hf :
      SomeLocalRings.RingHom.StabilizesBaseFieldWith (𝕜 := 𝕜)
        (A := Polynomial 𝕜 ⧸ Ideal.span ({P₁} : Set (Polynomial 𝕜)))
        (B := Polynomial 𝕜 ⧸ Ideal.span ({P₂} : Set (Polynomial 𝕜))) f.toRingHom σ_f)
    (σX : Polynomial 𝕜 ≃+* Polynomial 𝕜)
    (hσX :
      σX Polynomial.X = Polynomial.X ∧
        SomeLocalRings.RingHom.StabilizesBaseFieldWith (𝕜 := 𝕜) (A := Polynomial 𝕜) (B := Polynomial 𝕜)
          σX.toRingHom σ_f)
    (Qf : Polynomial 𝕜) (hQf : Qf.natDegree < P₁.natDegree ∧ 1 ≤ Qf.natDegree)
    (fX : Polynomial 𝕜 →+* Polynomial 𝕜) (hfX_X : fX Polynomial.X = Qf)
    (hfX :
      SomeLocalRings.RingHom.StabilizesBaseFieldWith (𝕜 := 𝕜) (A := Polynomial 𝕜) (B := Polynomial 𝕜) fX σ_f)
    (hfX_def : ∀ P : Polynomial 𝕜, fX P = (σX P).comp Qf)
    (hIJ :
      (Ideal.span ({P₁} : Set (Polynomial 𝕜)) : Ideal (Polynomial 𝕜)) ≤
        Ideal.comap fX (Ideal.span ({P₂} : Set (Polynomial 𝕜))))
    (hf_ind :
      Ideal.quotientMap (I := Ideal.span ({P₁} : Set (Polynomial 𝕜)))
          (Ideal.span ({P₂} : Set (Polynomial 𝕜))) fX hIJ =
        f.toRingHom)
    (Sf : Polynomial 𝕜) (hSf : (σX P₁).comp Qf = Sf * P₂)
    (n : ℕ) (hn : 1 < n)
    (hIJn :
      (Ideal.span ({P₁ ^ n} : Set (Polynomial 𝕜)) : Ideal (Polynomial 𝕜)) ≤
        Ideal.comap fX (Ideal.span ({P₂ ^ n} : Set (Polynomial 𝕜)))) :
    ((∃ e :
          (Polynomial 𝕜 ⧸ Ideal.span ({P₁ ^ n} : Set (Polynomial 𝕜))) ≃+*
            (Polynomial 𝕜 ⧸ Ideal.span ({P₂ ^ n} : Set (Polynomial 𝕜))),
        e.toRingHom =
          Ideal.quotientMap (I := Ideal.span ({P₁ ^ n} : Set (Polynomial 𝕜)))
            (Ideal.span ({P₂ ^ n} : Set (Polynomial 𝕜))) fX hIJn) ∧
        SomeLocalRings.RingHom.StabilizesBaseFieldWith (𝕜 := 𝕜)
          (A := Polynomial 𝕜 ⧸ Ideal.span ({P₁ ^ n} : Set (Polynomial 𝕜)))
          (B := Polynomial 𝕜 ⧸ Ideal.span ({P₂ ^ n} : Set (Polynomial 𝕜)))
          (Ideal.quotientMap (I := Ideal.span ({P₁ ^ n} : Set (Polynomial 𝕜)))
            (Ideal.span ({P₂ ^ n} : Set (Polynomial 𝕜))) fX hIJn)
          σ_f) ↔
      Qf.derivative ≠ 0 := by
  have hfXn :
      SomeLocalRings.RingHom.StabilizesBaseFieldWith (𝕜 := 𝕜)
        (A := Polynomial 𝕜 ⧸ Ideal.span ({P₁ ^ n} : Set (Polynomial 𝕜)))
        (B := Polynomial 𝕜 ⧸ Ideal.span ({P₂ ^ n} : Set (Polynomial 𝕜)))
        (Ideal.quotientMap (I := Ideal.span ({P₁ ^ n} : Set (Polynomial 𝕜)))
          (Ideal.span ({P₂ ^ n} : Set (Polynomial 𝕜))) fX hIJn)
        σ_f :=
    Polynomial.stabilizesBaseFieldWith_quotientMap_pow (𝕜 := 𝕜) (P₁ := P₁) (P₂ := P₂) (n := n)
      (fX := fX) (σ_f := σ_f) hfX hIJn
  constructor
  · rintro ⟨hex, -⟩
    have hcop : IsCoprime Sf P₂ :=
      (isCoprime_iff_exists_ringEquiv_quotientMap_pow (𝕜 := 𝕜) P₁ P₂ hP₁ hP₂ f σ_f hf σX hσX Qf hQf fX hfX_X hfX hfX_def hIJ
          hf_ind Sf hSf n hn hIJn).2 hex
    exact
      (Polynomial.isCoprime_iff_derivative_ne_zero_of_quotientRingEquiv
        (𝕜 := 𝕜) P₁ P₂ hP₁ hP₂ f σ_f hf σX hσX Qf Sf hQf.1 hSf).1 hcop
  · intro hQ'
    have hcop : IsCoprime Sf P₂ :=
      (Polynomial.isCoprime_iff_derivative_ne_zero_of_quotientRingEquiv
        (𝕜 := 𝕜) P₁ P₂ hP₁ hP₂ f σ_f hf σX hσX Qf Sf hQf.1 hSf).2 hQ'
    refine ⟨?_, hfXn⟩
    exact
      (isCoprime_iff_exists_ringEquiv_quotientMap_pow (𝕜 := 𝕜) P₁ P₂ hP₁ hP₂ f σ_f hf σX hσX Qf hQf fX hfX_X hfX hfX_def hIJ
          hf_ind Sf hSf n hn hIJn).1 hcop

/--
Let a ring equivalence between quotients by irreducible polynomials stabilize the base field
via `σ_f` and be induced by coefficient twist and substitution by `Qf` of positive degree
less than `P₁.natDegree`. If the formal derivative of `Qf` is nonzero, then for every
positive exponent the quotients by the corresponding powers are ring equivalent, with
the same action `σ_f` on the base field.
-/
theorem exists_stabilized_ringEquiv_quotient_pow_of_derivative_ne_zero
    (P₁ P₂ : Polynomial 𝕜) (hP₁ : Irreducible P₁) (hP₂ : Irreducible P₂)
    (f :
      (Polynomial 𝕜 ⧸ Ideal.span ({P₁} : Set (Polynomial 𝕜))) ≃+*
        (Polynomial 𝕜 ⧸ Ideal.span ({P₂} : Set (Polynomial 𝕜))))
    (σ_f : 𝕜 ≃+* 𝕜)
    (hf :
      SomeLocalRings.RingHom.StabilizesBaseFieldWith (𝕜 := 𝕜)
        (A := Polynomial 𝕜 ⧸ Ideal.span ({P₁} : Set (Polynomial 𝕜)))
        (B := Polynomial 𝕜 ⧸ Ideal.span ({P₂} : Set (Polynomial 𝕜))) f.toRingHom σ_f)
    (σX : Polynomial 𝕜 ≃+* Polynomial 𝕜)
    (hσX :
      σX Polynomial.X = Polynomial.X ∧
        SomeLocalRings.RingHom.StabilizesBaseFieldWith (𝕜 := 𝕜) (A := Polynomial 𝕜) (B := Polynomial 𝕜)
          σX.toRingHom σ_f)
    (Qf : Polynomial 𝕜) (hQf : Qf.natDegree < P₁.natDegree ∧ 1 ≤ Qf.natDegree)
    (fX : Polynomial 𝕜 →+* Polynomial 𝕜) (hfX_X : fX Polynomial.X = Qf)
    (hfX :
      SomeLocalRings.RingHom.StabilizesBaseFieldWith (𝕜 := 𝕜) (A := Polynomial 𝕜) (B := Polynomial 𝕜) fX σ_f)
    (hfX_def : ∀ P : Polynomial 𝕜, fX P = (σX P).comp Qf)
    (hIJ :
      (Ideal.span ({P₁} : Set (Polynomial 𝕜)) : Ideal (Polynomial 𝕜)) ≤
        Ideal.comap fX (Ideal.span ({P₂} : Set (Polynomial 𝕜))))
    (hf_ind :
      Ideal.quotientMap (I := Ideal.span ({P₁} : Set (Polynomial 𝕜)))
          (Ideal.span ({P₂} : Set (Polynomial 𝕜))) fX hIJ =
        f.toRingHom)
    (hQf' : Qf.derivative ≠ 0) :
    ∀ n : ℕ,
      1 ≤ n →
        ∃ e :
          (Polynomial 𝕜 ⧸ Ideal.span ({P₁ ^ n} : Set (Polynomial 𝕜))) ≃+*
            (Polynomial 𝕜 ⧸ Ideal.span ({P₂ ^ n} : Set (Polynomial 𝕜))),
          SomeLocalRings.RingHom.StabilizesBaseFieldWith (𝕜 := 𝕜)
            (A := Polynomial 𝕜 ⧸ Ideal.span ({P₁ ^ n} : Set (Polynomial 𝕜)))
            (B := Polynomial 𝕜 ⧸ Ideal.span ({P₂ ^ n} : Set (Polynomial 𝕜))) e.toRingHom σ_f := by
  classical
  have hP₁mem : P₁ ∈ Ideal.span ({P₁} : Set (Polynomial 𝕜)) :=
    Ideal.subset_span (by simp)
  have hcomap : P₁ ∈ Ideal.comap fX (Ideal.span ({P₂} : Set (Polynomial 𝕜))) :=
    hIJ hP₁mem
  have hfX_P₁_mem : fX P₁ ∈ Ideal.span ({P₂} : Set (Polynomial 𝕜)) :=
    hcomap
  have hcomp_mem : (σX P₁).comp Qf ∈ Ideal.span ({P₂} : Set (Polynomial 𝕜)) := by
    simpa [hfX_def] using hfX_P₁_mem
  rcases (Ideal.mem_span_singleton.mp hcomp_mem) with ⟨Sf, hSf'⟩
  have hSf : (σX P₁).comp Qf = Sf * P₂ := by
    simpa [mul_comm] using hSf'
  have hfX_P₁ : fX P₁ = Sf * P₂ := by
    calc
      fX P₁ = (σX P₁).comp Qf := hfX_def P₁
      _ = Sf * P₂ := hSf
  have hfX_P₁' : fX P₁ = P₂ * Sf := by
    calc
      fX P₁ = (σX P₁).comp Qf := hfX_def P₁
      _ = P₂ * Sf := hSf'

  intro n hn
  cases n with
  | zero =>
      cases (Nat.not_succ_le_zero 0 hn)
  | succ n =>
      cases n with
      | zero =>
          have hI₁ :
              (Ideal.span ({P₁ ^ (1 : ℕ)} : Set (Polynomial 𝕜)) : Ideal (Polynomial 𝕜)) =
                Ideal.span ({P₁} : Set (Polynomial 𝕜)) := by
            simp
          have hI₂ :
              (Ideal.span ({P₂ ^ (1 : ℕ)} : Set (Polynomial 𝕜)) : Ideal (Polynomial 𝕜)) =
                Ideal.span ({P₂} : Set (Polynomial 𝕜)) := by
            simp
          let e₁ :
              (Polynomial 𝕜 ⧸ Ideal.span ({P₁ ^ (1 : ℕ)} : Set (Polynomial 𝕜))) ≃+*
                (Polynomial 𝕜 ⧸ Ideal.span ({P₁} : Set (Polynomial 𝕜))) :=
            Ideal.quotEquivOfEq (R := Polynomial 𝕜)
              (I := Ideal.span ({P₁ ^ (1 : ℕ)} : Set (Polynomial 𝕜)))
              (J := Ideal.span ({P₁} : Set (Polynomial 𝕜))) hI₁
          let e₂ :
              (Polynomial 𝕜 ⧸ Ideal.span ({P₂ ^ (1 : ℕ)} : Set (Polynomial 𝕜))) ≃+*
                (Polynomial 𝕜 ⧸ Ideal.span ({P₂} : Set (Polynomial 𝕜))) :=
            Ideal.quotEquivOfEq (R := Polynomial 𝕜)
              (I := Ideal.span ({P₂ ^ (1 : ℕ)} : Set (Polynomial 𝕜)))
              (J := Ideal.span ({P₂} : Set (Polynomial 𝕜))) hI₂
          refine ⟨(e₁.trans f).trans e₂.symm, ?_⟩
          intro a
          have hmk₁ :
              algebraMap 𝕜 (Polynomial 𝕜 ⧸ Ideal.span ({P₁ ^ (1 : ℕ)} : Set (Polynomial 𝕜))) a =
                Ideal.Quotient.mk (Ideal.span ({P₁ ^ (1 : ℕ)} : Set (Polynomial 𝕜)))
                  (Polynomial.C a) := by
            simpa [Polynomial.algebraMap_eq] using
              (Ideal.Quotient.mk_algebraMap (R₁ := 𝕜) (A := Polynomial 𝕜)
                  (I := Ideal.span ({P₁ ^ (1 : ℕ)} : Set (Polynomial 𝕜))) a).symm
          have hmk₂ :
              algebraMap 𝕜 (Polynomial 𝕜 ⧸ Ideal.span ({P₂ ^ (1 : ℕ)} : Set (Polynomial 𝕜)))
                  (σ_f a) =
                Ideal.Quotient.mk (Ideal.span ({P₂ ^ (1 : ℕ)} : Set (Polynomial 𝕜)))
                  (Polynomial.C (σ_f a)) := by
            simpa [Polynomial.algebraMap_eq] using
              (Ideal.Quotient.mk_algebraMap (R₁ := 𝕜) (A := Polynomial 𝕜)
                  (I := Ideal.span ({P₂ ^ (1 : ℕ)} : Set (Polynomial 𝕜))) (σ_f a)).symm
          have hf_mk :
              f (Ideal.Quotient.mk (Ideal.span ({P₁} : Set (Polynomial 𝕜))) (Polynomial.C a)) =
                Ideal.Quotient.mk (Ideal.span ({P₂} : Set (Polynomial 𝕜))) (Polynomial.C (σ_f a)) := by
            have hmk₁' :
                algebraMap 𝕜 (Polynomial 𝕜 ⧸ Ideal.span ({P₁} : Set (Polynomial 𝕜))) a =
                  Ideal.Quotient.mk (Ideal.span ({P₁} : Set (Polynomial 𝕜))) (Polynomial.C a) := by
              simpa [Polynomial.algebraMap_eq] using
                (Ideal.Quotient.mk_algebraMap (R₁ := 𝕜) (A := Polynomial 𝕜)
                    (I := Ideal.span ({P₁} : Set (Polynomial 𝕜))) a).symm
            have hmk₂' :
                algebraMap 𝕜 (Polynomial 𝕜 ⧸ Ideal.span ({P₂} : Set (Polynomial 𝕜))) (σ_f a) =
                  Ideal.Quotient.mk (Ideal.span ({P₂} : Set (Polynomial 𝕜)))
                    (Polynomial.C (σ_f a)) := by
              simpa [Polynomial.algebraMap_eq] using
                (Ideal.Quotient.mk_algebraMap (R₁ := 𝕜) (A := Polynomial 𝕜)
                    (I := Ideal.span ({P₂} : Set (Polynomial 𝕜))) (σ_f a)).symm
            simpa [hmk₁', hmk₂'] using hf a
          rw [hmk₁, hmk₂]
          simp [e₁, e₂, Ideal.quotEquivOfEq_symm, Ideal.quotEquivOfEq_mk, hf_mk]
      | succ n =>
          have hn' : 1 < Nat.succ (Nat.succ n) :=
            Nat.succ_lt_succ (Nat.succ_pos n)
          have hIJn :
              (Ideal.span ({P₁ ^ Nat.succ (Nat.succ n)} : Set (Polynomial 𝕜)) :
                  Ideal (Polynomial 𝕜)) ≤
                Ideal.comap fX
                  (Ideal.span ({P₂ ^ Nat.succ (Nat.succ n)} : Set (Polynomial 𝕜))) := by
            refine
              (Ideal.span_singleton_le_iff_mem
                    (I := Ideal.comap fX
                      (Ideal.span ({P₂ ^ Nat.succ (Nat.succ n)} : Set (Polynomial 𝕜))))
                    (x := P₁ ^ Nat.succ (Nat.succ n))).2 ?_
            change fX (P₁ ^ Nat.succ (Nat.succ n)) ∈
                Ideal.span ({P₂ ^ Nat.succ (Nat.succ n)} : Set (Polynomial 𝕜))
            refine (Ideal.mem_span_singleton).2 ?_
            refine ⟨Sf ^ Nat.succ (Nat.succ n), ?_⟩
            calc
              fX (P₁ ^ Nat.succ (Nat.succ n)) = (fX P₁) ^ Nat.succ (Nat.succ n) := by simp
              _ = (P₂ * Sf) ^ Nat.succ (Nat.succ n) := by simp [hfX_P₁']
              _ = P₂ ^ Nat.succ (Nat.succ n) * Sf ^ Nat.succ (Nat.succ n) := by
                simpa using (mul_pow P₂ Sf (Nat.succ (Nat.succ n)))

          rcases
              (exists_stabilized_ringEquiv_quotientMap_pow_iff_derivative_ne_zero (𝕜 := 𝕜) P₁ P₂ hP₁ hP₂ f σ_f hf σX hσX Qf hQf fX hfX_X hfX
                    hfX_def hIJ hf_ind Sf hSf (Nat.succ (Nat.succ n)) hn' hIJn).2 hQf' with
            ⟨⟨e, he⟩, hstab⟩
          refine ⟨e, ?_⟩
          have he_coe :
              (↑e :
                    (Polynomial 𝕜 ⧸ Ideal.span ({P₁ ^ Nat.succ (Nat.succ n)} : Set (Polynomial 𝕜))) →+*
                      (Polynomial 𝕜 ⧸ Ideal.span ({P₂ ^ Nat.succ (Nat.succ n)} : Set (Polynomial 𝕜)))) =
                  Ideal.quotientMap (I := Ideal.span ({P₁ ^ Nat.succ (Nat.succ n)} : Set (Polynomial 𝕜)))
                    (Ideal.span ({P₂ ^ Nat.succ (Nat.succ n)} : Set (Polynomial 𝕜))) fX hIJn := by
            simpa [RingEquiv.toRingHom_eq_coe] using he
          simpa [RingEquiv.toRingHom_eq_coe, he_coe] using hstab

set_option maxHeartbeats 800000 in
/--
Suppose a base-field-stabilizing ring equivalence between quotients by positive powers
of irreducible polynomials sends the class of `X` to the class of `R`. If the formal
derivative of the remainder `R % P₂` is nonzero, the power quotients are ring equivalent
at every positive exponent. This remainder is independent of the representative `R`.
-/
theorem nonempty_ringEquiv_quotient_pow_of_mod_derivative_ne_zero
    (P₁ P₂ : Polynomial 𝕜) (hP₁ : Irreducible P₁) (hP₂ : Irreducible P₂)
    (m : ℕ) (hm : 1 ≤ m)
    (f_m :
      (Polynomial 𝕜 ⧸ Ideal.span ({P₁ ^ m} : Set (Polynomial 𝕜))) ≃+*
        (Polynomial 𝕜 ⧸ Ideal.span ({P₂ ^ m} : Set (Polynomial 𝕜))))
    (hf_m :
      SomeLocalRings.RingHom.StabilizesBaseField (𝕜 := 𝕜)
        (A := Polynomial 𝕜 ⧸ Ideal.span ({P₁ ^ m} : Set (Polynomial 𝕜)))
        (B := Polynomial 𝕜 ⧸ Ideal.span ({P₂ ^ m} : Set (Polynomial 𝕜))) f_m.toRingHom)
    (hX :
      ∃ R : Polynomial 𝕜,
        f_m
            ((Ideal.Quotient.mk (Ideal.span ({P₁ ^ m} : Set (Polynomial 𝕜)))) Polynomial.X) =
          (Ideal.Quotient.mk (Ideal.span ({P₂ ^ m} : Set (Polynomial 𝕜)))) R ∧
          ((R % P₂).derivative ≠ 0)) :
    ∀ n : ℕ,
      1 ≤ n →
        Nonempty
          ((Polynomial 𝕜 ⧸ Ideal.span ({P₁ ^ n} : Set (Polynomial 𝕜))) ≃+*
            (Polynomial 𝕜 ⧸ Ideal.span ({P₂ ^ n} : Set (Polynomial 𝕜)))) := by
  classical
  rcases hf_m with ⟨σ_f, hf_m_with⟩
  rcases hX with ⟨R, hR, hR'⟩

  -- Ideals for the various quotients.
  let I₁m : Ideal (Polynomial 𝕜) := Ideal.span ({P₁ ^ m} : Set (Polynomial 𝕜))
  let I₂m : Ideal (Polynomial 𝕜) := Ideal.span ({P₂ ^ m} : Set (Polynomial 𝕜))
  let I₁ : Ideal (Polynomial 𝕜) := Ideal.span ({P₁} : Set (Polynomial 𝕜))
  let I₂ : Ideal (Polynomial 𝕜) := Ideal.span ({P₂} : Set (Polynomial 𝕜))

  have hI₂m_le : I₂m ≤ I₂ := by
    simpa only [I₂m, I₂, Ideal.span_singleton_pow] using
      (Ideal.pow_le_self (I := I₂) (Nat.ne_of_gt hm))
  have hI₂max : I₂.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hP₂

  -- The canonical projection `𝕜[X]/(P₂^m) → 𝕜[X]/(P₂)`.
  let π₂ : (Polynomial 𝕜 ⧸ I₂m) →+* (Polynomial 𝕜 ⧸ I₂) := Ideal.Quotient.factor hI₂m_le

  -- Compose `f_m` with `π₂` to get a map `𝕜[X] → 𝕜[X]/(P₂)`.
  let g : Polynomial 𝕜 →+* (Polynomial 𝕜 ⧸ I₂) :=
    (π₂.comp f_m.toRingHom).comp (Ideal.Quotient.mk I₁m)

  have hgP₁ : g P₁ = 0 := by
    let xq : Polynomial 𝕜 ⧸ I₁m := (Ideal.Quotient.mk I₁m) P₁
    have hxq : xq ^ m = 0 := by
      have hx : (Ideal.Quotient.mk I₁m) (P₁ ^ m) = 0 := by
        apply (Ideal.Quotient.eq_zero_iff_mem).2
        exact Ideal.subset_span (by simp)
      calc
        xq ^ m = (Ideal.Quotient.mk I₁m) (P₁ ^ m) := by simp [xq]
        _ = 0 := hx
    have hnil : (g P₁) ^ m = 0 := by
      have hpow : (f_m.toRingHom xq) ^ m = f_m.toRingHom (xq ^ m) := by
        simp
      calc
        (g P₁) ^ m = (π₂ (f_m.toRingHom xq)) ^ m := by rfl
        _ = π₂ ((f_m.toRingHom xq) ^ m) := by simp
        _ = π₂ (f_m.toRingHom (xq ^ m)) := by rw [hpow]
        _ = 0 := by simp [hxq]
    -- The residue quotient has no nonzero nilpotent elements because its ideal is prime.
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (g P₁)
    rw [← hp, ← map_pow] at hnil
    exact hp ▸ Ideal.Quotient.eq_zero_iff_mem.mpr
      (hI₂max.isPrime.mem_of_pow_mem m (Ideal.Quotient.eq_zero_iff_mem.mp hnil))

  have hker : ∀ a ∈ I₁, g a = 0 := by
    intro a ha
    have ha' : a ∈ Ideal.span ({P₁} : Set (Polynomial 𝕜)) := by simpa [I₁] using ha
    rcases (Ideal.mem_span_singleton.mp ha') with ⟨b, rfl⟩
    simp [map_mul, hgP₁]

  -- Induced map on residue fields.
  let φ : (Polynomial 𝕜 ⧸ I₁) →+* (Polynomial 𝕜 ⧸ I₂) := Ideal.Quotient.lift I₁ g hker

  have hφ_stab :
      SomeLocalRings.RingHom.StabilizesBaseFieldWith (𝕜 := 𝕜)
        (A := Polynomial 𝕜 ⧸ I₁) (B := Polynomial 𝕜 ⧸ I₂) φ σ_f := by
    intro a
    have hmk₁ :
        algebraMap 𝕜 (Polynomial 𝕜 ⧸ I₁) a =
          Ideal.Quotient.mk I₁ (Polynomial.C a) := by
      simpa [Polynomial.algebraMap_eq] using
        (Ideal.Quotient.mk_algebraMap (R₁ := 𝕜) (A := Polynomial 𝕜) (I := I₁) a).symm
    have hmk₁m :
        algebraMap 𝕜 (Polynomial 𝕜 ⧸ I₁m) a =
          Ideal.Quotient.mk I₁m (Polynomial.C a) := by
      simpa [Polynomial.algebraMap_eq] using
        (Ideal.Quotient.mk_algebraMap (R₁ := 𝕜) (A := Polynomial 𝕜) (I := I₁m) a).symm
    have hmk₂ :
        algebraMap 𝕜 (Polynomial 𝕜 ⧸ I₂) (σ_f a) =
          Ideal.Quotient.mk I₂ (Polynomial.C (σ_f a)) := by
      simpa [Polynomial.algebraMap_eq] using
        (Ideal.Quotient.mk_algebraMap (R₁ := 𝕜) (A := Polynomial 𝕜) (I := I₂) (σ_f a)).symm
    have hmk₂m :
        algebraMap 𝕜 (Polynomial 𝕜 ⧸ I₂m) (σ_f a) =
          Ideal.Quotient.mk I₂m (Polynomial.C (σ_f a)) := by
      simpa [Polynomial.algebraMap_eq] using
        (Ideal.Quotient.mk_algebraMap (R₁ := 𝕜) (A := Polynomial 𝕜) (I := I₂m) (σ_f a)).symm
    have hf_m_mk :
        f_m.toRingHom (Ideal.Quotient.mk I₁m (Polynomial.C a)) =
          Ideal.Quotient.mk I₂m (Polynomial.C (σ_f a)) := by
      -- Rewrite the stabilization property of `f_m` in terms of quotient representatives.
      rw [← hmk₁m, ← hmk₂m]
      exact hf_m_with a
    calc
      φ (algebraMap 𝕜 (Polynomial 𝕜 ⧸ I₁) a) =
          φ (Ideal.Quotient.mk I₁ (Polynomial.C a)) := by simp [hmk₁]
      _ = g (Polynomial.C a) := by simp [φ]
      _ = π₂ (f_m.toRingHom (Ideal.Quotient.mk I₁m (Polynomial.C a))) := by rfl
      _ = π₂ (Ideal.Quotient.mk I₂m (Polynomial.C (σ_f a))) := by
          simpa using congrArg (fun x => π₂ x) hf_m_mk
      _ = Ideal.Quotient.mk I₂ (Polynomial.C (σ_f a)) := by simp [π₂]
      _ = algebraMap 𝕜 (Polynomial 𝕜 ⧸ I₂) (σ_f a) := by simp [hmk₂]

  -- Build a ring isomorphism of residue fields from `φ` using finite-dimensionality.
  have hI₁max : I₁.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hP₁
  have hker_ne_top : RingHom.ker g ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one, RingHom.mem_ker, map_one]
    intro h
    apply hI₂max.ne_top
    exact I₂.eq_top_iff_one.mpr (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hinjφ : Function.Injective φ :=
    RingHom.lift_injective_of_ker_le_ideal I₁ hker
      (hI₁max.eq_of_le hker_ne_top (fun a ha => RingHom.mem_ker.mpr (hker a ha))).ge

  have hfinite₁m : FiniteDimensional 𝕜 (Polynomial 𝕜 ⧸ I₁m) :=
    finiteDimensional_quotient_span_of_ne_zero (P₁ ^ m) (pow_ne_zero m hP₁.ne_zero)
  have hfinite₂m : FiniteDimensional 𝕜 (Polynomial 𝕜 ⧸ I₂m) :=
    finiteDimensional_quotient_span_of_ne_zero (P₂ ^ m) (pow_ne_zero m hP₂.ne_zero)
  have hfinite₁ : FiniteDimensional 𝕜 (Polynomial 𝕜 ⧸ I₁) :=
    finiteDimensional_quotient_span_of_ne_zero P₁ hP₁.ne_zero
  have hfinite₂ : FiniteDimensional 𝕜 (Polynomial 𝕜 ⧸ I₂) :=
    finiteDimensional_quotient_span_of_ne_zero P₂ hP₂.ne_zero

  have hfinrank_pow :
      Module.finrank 𝕜 (Polynomial 𝕜 ⧸ I₁m) =
        Module.finrank 𝕜 (Polynomial 𝕜 ⧸ I₂m) :=
    @SomeLocalRings.finrank_eq_of_ringEquiv 𝕜 _ _ _ _ _ _ _
      hfinite₁m hfinite₂m f_m σ_f hf_m_with

  have hdeg₁₂ : P₁.natDegree = P₂.natDegree := by
    have hndpow : (P₁ ^ m).natDegree = (P₂ ^ m).natDegree := by
      simpa [I₁m, I₂m, finrank_quotient_span_eq_natDegree] using hfinrank_pow
    have hmpos : 0 < m := (Nat.succ_le_iff).1 hm
    have hmul : m * P₁.natDegree = m * P₂.natDegree := by
      simpa [Polynomial.natDegree_pow] using hndpow
    exact Nat.mul_left_cancel hmpos hmul

  have hfinrank :
      Module.finrank 𝕜 (Polynomial 𝕜 ⧸ I₁) =
        Module.finrank 𝕜 (Polynomial 𝕜 ⧸ I₂) := by
    calc
      Module.finrank 𝕜 (Polynomial 𝕜 ⧸ I₁) = P₁.natDegree := by
        simp [I₁, finrank_quotient_span_eq_natDegree]
      _ = P₂.natDegree := by simp [hdeg₁₂]
      _ = Module.finrank 𝕜 (Polynomial 𝕜 ⧸ I₂) := by
        simp [I₂, finrank_quotient_span_eq_natDegree]

  rcases
      @SomeLocalRings.exists_ringEquiv_of_injective_of_finrank_eq 𝕜 _ _ _ _ _ _ _
        hfinite₁ hfinite₂ φ σ_f hφ_stab hinjφ hfinrank with
    ⟨f, hf_indφ⟩

  have hf_stab :
      SomeLocalRings.RingHom.StabilizesBaseFieldWith (𝕜 := 𝕜)
        (A := Polynomial 𝕜 ⧸ Ideal.span ({P₁} : Set (Polynomial 𝕜)))
        (B := Polynomial 𝕜 ⧸ Ideal.span ({P₂} : Set (Polynomial 𝕜))) f.toRingHom σ_f := by
    -- `f.toRingHom` is `φ`, so transfer stabilization.
    have hf_coe :
        (↑f : (Polynomial 𝕜 ⧸ I₁) →+* (Polynomial 𝕜 ⧸ I₂)) = φ := by
      simpa [RingEquiv.toRingHom_eq_coe] using hf_indφ
    have hf_stab_coe :
        SomeLocalRings.RingHom.StabilizesBaseFieldWith (𝕜 := 𝕜)
          (A := Polynomial 𝕜 ⧸ I₁) (B := Polynomial 𝕜 ⧸ I₂) (↑f) σ_f := by
      simpa [hf_coe] using hφ_stab
    have hf_stab' :
        SomeLocalRings.RingHom.StabilizesBaseFieldWith (𝕜 := 𝕜)
          (A := Polynomial 𝕜 ⧸ I₁) (B := Polynomial 𝕜 ⧸ I₂) f.toRingHom σ_f := by
      simpa [RingEquiv.toRingHom_eq_coe] using hf_stab_coe
    simpa [I₁, I₂] using hf_stab'

  -- The lift fixing X is the coefficient twist by the scalar automorphism.
  let σX := Polynomial.mapEquiv σ_f
  have hσX : σX Polynomial.X = Polynomial.X ∧
      SomeLocalRings.RingHom.StabilizesBaseFieldWith σX.toRingHom σ_f :=
    ⟨SomeLocalRings.polynomial_mapEquiv_fix_X σ_f,
      SomeLocalRings.polynomial_mapEquiv_stabilizesBaseFieldWith σ_f⟩
  let hLift := ExistsUnique.exists
    (SomeLocalRings.existsUnique_polynomialRingEquiv_stabilizesBaseFieldWith_fixing_X σ_f)
  have hLift_eq : Classical.choose hLift = σX :=
    SomeLocalRings.polynomialRingEquiv_eq_mapEquiv_of_fix_X_of_stabilizesBaseFieldWith
      σ_f _ (Classical.choose_spec hLift).1 (Classical.choose_spec hLift).2
  obtain ⟨hdeg', hSubstitution⟩ := SomeLocalRings.proposition_2_4 P₁ P₂ hP₁ hP₂ f σ_f hf_stab
  obtain ⟨Qf, ⟨hQfdeg, fX, hfX_X, hfX, hfX_def, ⟨hIJ, hf_ind⟩, _⟩, _⟩ :=
    hSubstitution
  have hfX_comp (P : Polynomial 𝕜) : fX P = (σX P).comp Qf := by
    have hP := hfX_def P
    change fX P = ((Classical.choose hLift) P).comp Qf at hP
    rwa [hLift_eq] at hP

  -- Identify the reduced substitution polynomial with the remainder `R % P₂`.
  have hf_X_eq :
      f (Ideal.Quotient.mk (Ideal.span ({P₁} : Set (Polynomial 𝕜))) Polynomial.X) =
        Ideal.Quotient.mk (Ideal.span ({P₂} : Set (Polynomial 𝕜))) (R % P₂) := by
    -- First compute the same identity for `φ`, then transfer it to `f` using `hf_indφ`.
    have hφ_X :
        φ (Ideal.Quotient.mk I₁ Polynomial.X) =
          Ideal.Quotient.mk I₂ (R % P₂) := by
      calc
        φ (Ideal.Quotient.mk I₁ Polynomial.X) = g Polynomial.X := by simp [φ]
        _ = π₂ (f_m.toRingHom
              (Ideal.Quotient.mk I₁m Polynomial.X)) := by rfl
        _ = π₂ (Ideal.Quotient.mk I₂m R) := by
            have hR_to :
                f_m.toRingHom (Ideal.Quotient.mk I₁m Polynomial.X) =
                  Ideal.Quotient.mk I₂m R := by
              simpa [I₁m, I₂m] using hR
            rw [hR_to]
        _ = Ideal.Quotient.mk I₂ R := by
          simp [π₂]
        _ = Ideal.Quotient.mk I₂ (R % P₂) := by
          symm
          simpa [I₂] using SomeLocalRings.quotient_mk_mod_eq_mk (𝕜 := 𝕜) P₂ R
    have hf_to :
        f.toRingHom (Ideal.Quotient.mk I₁ Polynomial.X) =
          Ideal.Quotient.mk I₂ (R % P₂) := by
      have hcomp :=
        congrArg (fun h => h (Ideal.Quotient.mk I₁ Polynomial.X)) hf_indφ
      exact hcomp.trans hφ_X
    simpa [I₁, I₂] using hf_to

  have hf_mkX_Qf :
      f (Ideal.Quotient.mk (Ideal.span ({P₁} : Set (Polynomial 𝕜))) Polynomial.X) =
        Ideal.Quotient.mk (Ideal.span ({P₂} : Set (Polynomial 𝕜))) Qf := by
    let mk₁ :
        Polynomial 𝕜 →+* (Polynomial 𝕜 ⧸ Ideal.span ({P₁} : Set (Polynomial 𝕜))) :=
      Ideal.Quotient.mk _
    let mk₂ :
        Polynomial 𝕜 →+* (Polynomial 𝕜 ⧸ Ideal.span ({P₂} : Set (Polynomial 𝕜))) :=
      Ideal.Quotient.mk _
    have h := congrArg (fun g =>
        g (mk₁ Polynomial.X)) hf_ind
    -- `hf_ind` says the quotient map induced by `fX` agrees with `f`.
    have h' :
        mk₂ (fX Polynomial.X) =
          f.toRingHom (mk₁ Polynomial.X) := by
      simpa [mk₁, mk₂, Ideal.quotientMap_mk] using h
    -- Use the defining property `fX X = Qf`.
    simpa [mk₁, mk₂, hfX_X] using h'.symm

  have hmk_eq :
      Ideal.Quotient.mk (Ideal.span ({P₂} : Set (Polynomial 𝕜))) Qf =
        Ideal.Quotient.mk (Ideal.span ({P₂} : Set (Polynomial 𝕜))) (R % P₂) := by
    -- Compare the two expressions for `f(X)`.
    calc
      Ideal.Quotient.mk (Ideal.span ({P₂} : Set (Polynomial 𝕜))) Qf =
          f (Ideal.Quotient.mk (Ideal.span ({P₁} : Set (Polynomial 𝕜))) Polynomial.X) := by
            simpa using hf_mkX_Qf.symm
      _ = Ideal.Quotient.mk (Ideal.span ({P₂} : Set (Polynomial 𝕜))) (R % P₂) := hf_X_eq

  have hQfdeg₂ : Qf.natDegree < P₂.natDegree := by
    simpa [hdeg'] using hQfdeg
  have hRdeg₂ : (R % P₂).natDegree < P₂.natDegree := by
    have hP₂deg0 : P₂.natDegree ≠ 0 := by
      exact ne_of_gt hP₂.natDegree_pos
    simpa using Polynomial.natDegree_mod_lt R hP₂deg0

  have hQf_eq_mod : Qf = R % P₂ :=
    SomeLocalRings.prop2_4_unique_reduced_poly_rep (𝕜 := 𝕜) (P := P₂) hQfdeg₂ hRdeg₂ (by simpa using hmk_eq)

  have hQf' : Qf.derivative ≠ 0 := by
    simpa [hQf_eq_mod] using hR'

  have hQf_pos : 1 ≤ Qf.natDegree := by
    have hQf0 : Qf.natDegree ≠ 0 := by
      intro h0
      have hconst : Qf = Polynomial.C (Qf.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
      have : Qf.derivative = 0 := by
        rw [hconst]
        simp
      exact hQf' this
    exact (Nat.succ_le_iff).2 (Nat.pos_of_ne_zero hQf0)

  intro n hn
  obtain ⟨e, _⟩ :=
    exists_stabilized_ringEquiv_quotient_pow_of_derivative_ne_zero
      P₁ P₂ hP₁ hP₂ f σ_f hf_stab σX hσX Qf ⟨hQfdeg, hQf_pos⟩ fX hfX_X hfX
      hfX_comp hIJ hf_ind hQf' n hn
  exact ⟨e⟩

end Polynomial

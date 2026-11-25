module

public import ReasLib.Algebra.Polynomial.Roots
public import ReasLib.RingTheory.Polynomial.LocalRing
public import ReasLib.RingTheory.Polynomial.Quotient
public import Mathlib.FieldTheory.AlgebraicClosure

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

end Polynomial

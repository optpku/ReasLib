/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.QuotSMulTop
public import stacks_project.Chap10.Example_10_119_5.LaurentCoefficientUnion

@[expose] public section

noncomputable section

universe u

open PowerSeries IsLocalRing
open AdicCompletion
open scoped Pointwise

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [ExpChar k p]

open scoped PthPowerSubfield

local notation "A" => finitePthPowerCoefficientSubring k p

/-- Helper for Chap10 Example 10 119 5: a countable linearly independent family rules out
finite dimensionality. -/
lemma not_finiteDimensional_of_nat_linearIndependent
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (h : ∃ v : ℕ → E, LinearIndependent F v) :
    ¬ FiniteDimensional F E := by
  -- A finite-dimensional vector space cannot contain a countably infinite independent family.
  intro hfinite
  obtain ⟨v, hv⟩ := h
  letI : FiniteDimensional F E := hfinite
  have hlt : Cardinal.mk ℕ < Cardinal.aleph0 :=
    hv.lt_aleph0_of_finiteDimensional
  exact (not_lt_of_ge (by simp : Cardinal.aleph0 ≤ Cardinal.mk ℕ)) hlt

/-- Helper for Chap10 Example 10 119 5: the coefficient DVR uniformizer viewed as an element
of the coefficient subring. -/
abbrev finitePthPowerCoefficientSubring_uniformizer : ↥A :=
  ⟨PowerSeries.X, X_mem_finitePthPowerCoefficientSubring k p⟩

omit [Fact p.Prime] in
/-- Helper for Chap10 Example 10 119 5: powers of the coefficient DVR uniformizer are the
corresponding powers of `X` in the ambient power-series ring. -/
lemma finitePthPowerCoefficientSubring_uniformizer_pow_coe (n : ℕ) :
    ((finitePthPowerCoefficientSubring_uniformizer k p) ^ n : PowerSeries k) =
      (PowerSeries.X : PowerSeries k) ^ n := by
  -- The subring coercion commutes with multiplication, so powers remain ambient `X`-powers.
  rfl

omit [Fact p.Prime] in
/-- Helper for Chap10 Example 10 119 5: the canonical embedding of `k[[X]]` into its fraction
field is injective after restricting scalars to the coefficient subring. -/
lemma powerSeries_fractionRingEmbedding_injectiveLinear :
    Function.Injective
      ((Algebra.linearMap (PowerSeries k) (FractionRing (PowerSeries k))).restrictScalars ↥A) := by
  -- Injectivity is the canonical fraction-ring injectivity for the domain `k[[X]]`.
  intro f g hfg
  exact IsFractionRing.injective (PowerSeries k) (FractionRing (PowerSeries k)) hfg

omit [Fact p.Prime] in
/-- Helper for Chap10 Example 10 119 5: span membership can be pulled back through an
injective linear map when the spanning family is mapped pointwise. -/
lemma mem_span_range_of_injectiveLinear_map_mem_span_range
    {R M N ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N]
    (L : M →ₗ[R] N) (hL : Function.Injective L) {s : ι → M} {x : M}
    (hx : L x ∈ Submodule.span R (Set.range fun i ↦ L (s i))) :
    x ∈ Submodule.span R (Set.range s) := by
  -- Identify the mapped span with the span of the mapped generators.
  have hmap :
      (Submodule.span R (Set.range s)).map L =
        Submodule.span R (Set.range fun i ↦ L (s i)) := by
    rw [Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨z, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨s i, ⟨i, rfl⟩, rfl⟩
  -- A preimage in the original span is forced to be `x` by injectivity.
  rw [← hmap] at hx
  rcases hx with ⟨y, hy, hyx⟩
  have hxy : y = x := hL hyx
  simpa [hxy] using hy

omit [Fact p.Prime] in
/-- Helper for Chap10 Example 10 119 5: an `A`-span relation among embedded power series in
the ambient fraction field pulls back to the same `A`-span relation in `k[[X]]`. -/
lemma powerSeries_fractionRing_mem_span_pullback
    {ι : Type*} {s : ι → PowerSeries k} {f : PowerSeries k}
    (hf :
      algebraMap (PowerSeries k) (FractionRing (PowerSeries k)) f ∈
        Submodule.span ↥A
          (Set.range fun i ↦
            algebraMap (PowerSeries k) (FractionRing (PowerSeries k)) (s i))) :
    f ∈ Submodule.span ↥A (Set.range s) := by
  -- Apply the abstract pullback lemma to the fraction-ring embedding, restricted to `A`.
  exact mem_span_range_of_injectiveLinear_map_mem_span_range
    ((Algebra.linearMap (PowerSeries k) (FractionRing (PowerSeries k))).restrictScalars ↥A)
    (powerSeries_fractionRingEmbedding_injectiveLinear k p) hf

/-- Helper for Chap10 Example 10 119 5: finite generation of a quotient `M / rM` can be
represented by finitely many chosen lifts in `M`. -/
lemma quotient_existsFiniteLifts_of_moduleFinite
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (r : R) [Module.Finite R (QuotSMulTop r M)] :
    ∃ (n : ℕ) (t : Fin n → M), ∀ f : M, ∃ g ∈ Submodule.span R (Set.range t),
      f - g ∈ r • (⊤ : Submodule R M) := by
  let q : M →ₗ[R] QuotSMulTop r M := Submodule.mkQ (r • (⊤ : Submodule R M))
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := QuotSMulTop r M)
  choose t ht using fun i : Fin n ↦ Submodule.mkQ_surjective (r • (⊤ : Submodule R M)) (s i)
  refine ⟨n, t, ?_⟩
  intro f
  -- Express the quotient class of `f` in the finite quotient span.
  have hf_span : (Submodule.Quotient.mk f : QuotSMulTop r M) ∈
      Submodule.span R (Set.range s) := by
    rw [hs]
    exact Submodule.mem_top
  have hmap :
      (Submodule.span R (Set.range t)).map q = Submodule.span R (Set.range s) := by
    rw [Submodule.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨m, ⟨i, rfl⟩, hmz⟩
      refine ⟨i, ?_⟩
      rw [← hmz, ht i]
    · rintro ⟨i, rfl⟩
      refine ⟨t i, ⟨i, rfl⟩, ?_⟩
      rw [ht i]
  -- Pull the quotient span expression back to a representative in the lifted span.
  rw [← hmap] at hf_span
  rcases hf_span with ⟨g, hg, hgf⟩
  refine ⟨g, hg, ?_⟩
  exact (Submodule.Quotient.eq (r • (⊤ : Submodule R M))).mp hgf.symm

omit [Fact p.Prime] in
/-- Helper for Chap10 Example 10 119 5: finite generation modulo the coefficient DVR
uniformizer admits finite lifts in the ambient power-series module. -/
lemma powerSeries_modUniformizer_existsFiniteLifts
    (hquot : Module.Finite ↥A
      (QuotSMulTop (finitePthPowerCoefficientSubring_uniformizer k p) (PowerSeries k))) :
    ∃ (n : ℕ) (t : Fin n → PowerSeries k), ∀ f : PowerSeries k,
      ∃ g ∈ Submodule.span ↥A (Set.range t),
        f - g ∈
          (finitePthPowerCoefficientSubring_uniformizer k p) •
            (⊤ : Submodule ↥A (PowerSeries k)) := by
  -- Use the quotient lifting lemma with the concrete coefficient-ring uniformizer.
  letI : Module.Finite ↥A
      (QuotSMulTop (finitePthPowerCoefficientSubring_uniformizer k p) (PowerSeries k)) :=
    hquot
  exact quotient_existsFiniteLifts_of_moduleFinite
    (finitePthPowerCoefficientSubring_uniformizer k p)

omit [Fact p.Prime] in
/-- Helper for Chap10 Example 10 119 5: the two natural maps
`A → Frac(A) → Frac(k[[X]])` and `A → k[[X]] → Frac(k[[X]])` agree. -/
lemma fractionRingPowerSeries_algebraMap_algebraMap (a : ↥A) :
    algebraMap (FractionRing ↥A) (FractionRing (PowerSeries k))
        (algebraMap ↥A (FractionRing ↥A) a) =
      algebraMap ↥A (FractionRing (PowerSeries k)) a := by
  -- The fraction-ring algebra map is the localization map induced by the inclusion `A ↪ k[[X]]`.
  let hA : Function.Injective (algebraMap ↥A (PowerSeries k)) := fun _ _ h ↦ Subtype.ext h
  change IsFractionRing.map hA (algebraMap ↥A (FractionRing ↥A) a) =
    algebraMap (PowerSeries k) (FractionRing (PowerSeries k))
      (algebraMap ↥A (PowerSeries k) a)
  exact
    (IsLocalization.map_eq
      (M := nonZeroDivisors ↥A)
      (S := FractionRing ↥A)
      (P := PowerSeries k)
      (T := nonZeroDivisors (PowerSeries k))
      (Q := FractionRing (PowerSeries k))
      (g := algebraMap ↥A (PowerSeries k))
      (hy := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective
        (algebraMap ↥A (PowerSeries k)) hA)
      a)

omit [Fact p.Prime] in
/-- Helper for Chap10 Example 10 119 5: the direct map from `A` to the ambient fraction field is
the subtype inclusion followed by the fraction-ring map. -/
lemma finitePthPowerCoefficientSubring_algebraMap_fractionRing_apply (a : ↥A) :
    algebraMap ↥A (FractionRing (PowerSeries k)) a =
      algebraMap (PowerSeries k) (FractionRing (PowerSeries k)) (a : PowerSeries k) := by
  -- This records the localization computation in the direction needed by the conductor witness.
  have hvia :
      algebraMap (FractionRing ↥A) (FractionRing (PowerSeries k))
          (algebraMap ↥A (FractionRing ↥A) a) =
        algebraMap (PowerSeries k) (FractionRing (PowerSeries k)) (a : PowerSeries k) := by
    have hA : Function.Injective (algebraMap ↥A (PowerSeries k)) := by
      intro x y h
      exact Subtype.ext h
    change IsFractionRing.map hA (algebraMap ↥A (FractionRing ↥A) a) =
      algebraMap (PowerSeries k) (FractionRing (PowerSeries k))
        (algebraMap ↥A (PowerSeries k) a)
    exact
      (IsLocalization.map_eq
        (M := nonZeroDivisors ↥A)
        (S := FractionRing ↥A)
        (P := PowerSeries k)
        (T := nonZeroDivisors (PowerSeries k))
        (Q := FractionRing (PowerSeries k))
      (g := algebraMap ↥A (PowerSeries k))
      (hy := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective
        (algebraMap ↥A (PowerSeries k)) hA)
      a)
  exact (fractionRingPowerSeries_algebraMap_algebraMap k p a).symm.trans hvia

/-- Helper for Chap10 Example 10 119 5: the fraction-field embedding of `k[[X]]` as an
`A`-algebra homomorphism. -/
noncomputable abbrev powerSeriesFractionAlgHom :
    PowerSeries k →ₐ[↥A] FractionRing (PowerSeries k) :=
  IsScalarTower.toAlgHom ↥A (PowerSeries k) (FractionRing (PowerSeries k))

omit [Fact p.Prime] in
/-- Helper for Chap10 Example 10 119 5: the fraction-field embedding of `k[[X]]` is injective
as an `A`-algebra homomorphism. -/
lemma powerSeriesFractionAlgHom_injective :
    Function.Injective (powerSeriesFractionAlgHom k p) := by
  -- This is the same map as the canonical fraction-ring linear embedding.
  intro f g hfg
  exact powerSeries_fractionRingEmbedding_injectiveLinear k p hfg

/-- Helper for Chap10 Example 10 119 5: the image of `k[[X]]` inside its fraction field, viewed
as the intermediate `A`-subalgebra used by the conductor route. -/
noncomputable def powerSeriesFractionSubalgebra :
    Subalgebra ↥A (FractionRing (PowerSeries k)) :=
  (powerSeriesFractionAlgHom k p).range

omit [Fact p.Prime] in
/-- Helper for Chap10 Example 10 119 5: `k[[X]]` is `A`-algebra equivalent to its image in the
ambient fraction field. -/
noncomputable abbrev powerSeriesFractionSubalgebra_algEquiv :
    PowerSeries k ≃ₐ[↥A] powerSeriesFractionSubalgebra k p :=
  AlgEquiv.ofInjective (powerSeriesFractionAlgHom k p)
    (powerSeriesFractionAlgHom_injective k p)

omit [Fact p.Prime] in
/-- Helper for Chap10 Example 10 119 5: a nonzero conductor element embeds `k[[X]]` into the
finite image of `A`, hence makes `k[[X]]` finite as an `A`-module. -/
lemma moduleFinite_powerSeries_of_nonzero_conductor
    (hc : ∃ c : ↥A, c ≠ 0 ∧
      ∀ f : PowerSeries k, ∃ a : ↥A,
        algebraMap ↥A (PowerSeries k) a =
          algebraMap ↥A (PowerSeries k) c * f) :
    Module.Finite ↥A (PowerSeries k) := by
  obtain ⟨c, hc_ne, hcond⟩ := hc
  let Q : Submodule ↥A (PowerSeries k) :=
    LinearMap.range (Algebra.linearMap ↥A (PowerSeries k))
  haveI : Module.Finite ↥A Q := by
    -- The range of the inclusion is finite because it is a quotient of the rank-one module `A`.
    exact Module.Finite.of_surjective
      (Algebra.linearMap ↥A (PowerSeries k)).rangeRestrict
      (LinearMap.surjective_rangeRestrict (Algebra.linearMap ↥A (PowerSeries k)))
  have hc_image_ne : algebraMap ↥A (PowerSeries k) c ≠ 0 := by
    -- The subtype inclusion sends a nonzero coefficient-ring element to a nonzero power series.
    intro hc_zero
    exact hc_ne (Subtype.ext hc_zero)
  let μc : PowerSeries k →ₗ[↥A] Q :=
    { toFun := fun f ↦
        ⟨algebraMap ↥A (PowerSeries k) c * f, by
          obtain ⟨a, ha⟩ := hcond f
          exact ⟨a, by simpa [Q] using ha⟩⟩
      map_add' := by
        intro f g
        ext
        simp [mul_add]
      map_smul' := by
        intro a f
        ext
        simp [Algebra.smul_def, mul_comm, mul_left_comm] }
  have hμc_injective : Function.Injective μc := by
    -- Multiplication by the nonzero conductor is cancellative in the domain `k[[X]]`.
    intro f g hfg
    have hmul :
        algebraMap ↥A (PowerSeries k) c * f =
          algebraMap ↥A (PowerSeries k) c * g :=
      congrArg Subtype.val hfg
    have hmul_sub :
        algebraMap ↥A (PowerSeries k) c * (f - g) = 0 := by
      simpa [mul_sub, hmul]
    have hsub_zero : f - g = 0 := by
      rcases mul_eq_zero.mp hmul_sub with hc_zero | hfg_zero
      · exact False.elim (hc_image_ne hc_zero)
      · exact hfg_zero
    exact sub_eq_zero.mp hsub_zero
  -- Finite generation descends from the finite target of this injective linear map.
  exact Module.Finite.of_injective μc hμc_injective

omit [Fact p.Prime] in
/-- Helper for Chap10 Example 10 119 5: if the coefficient field extension `k / k^p` is finite,
then every ambient power series belongs to the coefficient subring. -/
lemma finitePthPowerCoefficientSubring_mem_of_finiteDimensional
    (hfin : FiniteDimensional (k^[p]) k) (f : PowerSeries k) :
    f ∈ A := by
  -- In the finite branch, the top intermediate field is finite over `k^p` and contains every
  -- coefficient, so it certifies membership in `A`.
  letI : FiniteDimensional (k^[p]) k := hfin
  have htopInjective :
      Function.Injective ((⊤ : IntermediateField (k^[p]) k).val.toLinearMap) := by
    intro x y h
    exact Subtype.ext h
  haveI : FiniteDimensional (k^[p]) (⊤ : IntermediateField (k^[p]) k) :=
    @FiniteDimensional.of_injective (k^[p]) (⊤ : IntermediateField (k^[p]) k)
      _ _ _ k _ _
      ((⊤ : IntermediateField (k^[p]) k).val.toLinearMap)
      htopInjective hfin
  have hcoeff : ∀ n, PowerSeries.coeff n f ∈ (⊤ : IntermediateField (k^[p]) k) := by
    intro n
    trivial
  exact hasFinitePthPowerCoefficientField_of_coeff_mem k p f ⊤ hcoeff

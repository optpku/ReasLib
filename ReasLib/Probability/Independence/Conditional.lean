/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Conditional
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-!
# Conditional independence

A family of sub-sigma-algebras is conditionally independent when conditional
probabilities of finite intersections factor almost surely. For random variables,
this condition is applied to the sigma-algebras they generate. Conditional
identical distribution requires equality of the conditional probabilities of
measurable preimages, and combining the two conditions gives conditional i.i.d.

The module relates these definitions to Mathlib's conditional independence
predicates and shows that conditional i.i.d. is preserved by injective
reindexing. Ordinary independence gives conditional independence over the
trivial sigma-algebra. Sub-sigma-algebras of the conditioning sigma-algebra
are also conditionally independent.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 12.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

universe u v w

variable {Ω : Type u} {ι : Type v} {E : Type w}
variable {m : MeasurableSpace Ω}

variable [mΩ : MeasurableSpace Ω] [MeasurableSpace E]

noncomputable section

/-- A family of sub-`σ`-algebras is conditionally independent given `m` if `m` and every
member of the family lie below the ambient `σ`-algebra, and the conditional probability of
each finite intersection of events from the corresponding sub-`σ`-algebras factors as the
product of their conditional probabilities almost surely. -/
@[expose] def IsConditionallyIndependent
    (m : MeasurableSpace Ω) (𝓖 : ι → MeasurableSpace Ω) (μ : @Measure Ω mΩ)
    [IsFiniteMeasure μ] : Prop :=
  m ≤ mΩ ∧
    (∀ i, 𝓖 i ≤ mΩ) ∧
    ∀ (s : Finset ι) {A : ι → Set Ω}, (∀ i, i ∈ s → MeasurableSet[𝓖 i] (A i)) →
      μ⟦⋂ i ∈ s, A i | m⟧ =ᵐ[μ] ∏ i ∈ s, μ⟦A i | m⟧

/-- A family of `E`-valued random variables is conditionally independent given `m` if each
coordinate is measurable and the generated sub-`σ`-algebras `σ(X i)` are conditionally
independent given `m`. -/
@[expose] def IsConditionallyIndependentFun
    (m : MeasurableSpace Ω) (X : ι → Ω → E) (μ : @Measure Ω mΩ) [IsFiniteMeasure μ] : Prop :=
  (∀ i, Measurable[mΩ] (X i)) ∧
    IsConditionallyIndependent (mΩ := mΩ) m
      (fun i ↦ MeasurableSpace.comap (X i) inferInstance) μ

/-- A family of `E`-valued random variables is conditionally identically distributed given the
sub-`σ`-algebra `m` if every coordinate is measurable and the conditional probabilities
`μ⟦X i ⁻¹' s | m⟧` agree almost surely for every measurable set `s`. -/
@[expose] def IsConditionallyIdentDistrib
    (m : MeasurableSpace Ω) (X : ι → Ω → E) (μ : @Measure Ω mΩ) [IsFiniteMeasure μ] : Prop :=
  m ≤ mΩ ∧
    (∀ i, Measurable[mΩ] (X i)) ∧
    ∀ i j s, MeasurableSet s → μ⟦X i ⁻¹' s | m⟧ =ᵐ[μ] μ⟦X j ⁻¹' s | m⟧

/-- A family of `E`-valued random variables is conditionally i.i.d. given the sub-`σ`-algebra `m`
if it is conditionally independent given `m` and all of its conditional distributions given `m`
agree almost surely on measurable sets. -/
@[expose] def IsConditionallyIID
    (m : MeasurableSpace Ω) (X : ι → Ω → E) (μ : @Measure Ω mΩ) [IsFiniteMeasure μ] : Prop :=
  IsConditionallyIndependentFun (mΩ := mΩ) m X μ ∧ IsConditionallyIdentDistrib (mΩ := mΩ) m X μ

/-- Every finite subset of `Bool` is one of the four canonical
cases `∅`, `{false}`, `{true}`, or `{false, true}`. -/
private lemma finset_bool_cases (s : Finset Bool) :
    s = ∅ ∨ s = {false} ∨ s = {true} ∨ s = ({false, true} : Finset Bool) := by
  -- Proof comment: a finite subset of a two-point type is determined by membership of `false`
  -- and `true`.
  by_cases hfalse : false ∈ s
  · by_cases htrue : true ∈ s
    · right
      right
      right
      ext b
      cases b with
      | false =>
          simp [hfalse]
      | true =>
          simp [htrue]
    · right
      left
      ext b
      cases b with
      | false =>
          simp [hfalse]
      | true =>
          simp [htrue]
  · by_cases htrue : true ∈ s
    · right
      right
      left
      ext b
      cases b with
      | false =>
          simp [hfalse]
      | true =>
          simp [htrue]
    · left
      ext b
      cases b with
      | false =>
          simp [hfalse]
      | true =>
          simp [htrue]

omit mΩ in
/-- Intersecting a Bool-indexed family over `{false, true}` yields
the intersection of its two branches. -/
private lemma biInter_bool_pair (A : Bool → Set Ω) :
    (⋂ i ∈ ({false, true} : Finset Bool), A i) = A false ∩ A true := by
  -- Proof comment: the two-element Bool finset contributes exactly the `false` and `true`
  -- branches.
  ext ω
  simp [Set.mem_inter_iff]

section Basic

variable {𝓖 : ι → MeasurableSpace Ω} {X : ι → Ω → E}
variable {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]

namespace IsConditionallyIndependent

/-- For a finite measure, a family of sub-`σ`-algebras contained in the conditioning
`σ`-algebra is conditionally independent given that `σ`-algebra. -/
theorem of_le (hm : m ≤ mΩ) (h𝓖 : ∀ i, 𝓖 i ≤ m) :
    IsConditionallyIndependent m 𝓖 μ := by
  refine ⟨hm, fun i ↦ (h𝓖 i).trans hm, ?_⟩
  intro s A hA
  let oneFun : Ω → ℝ := fun _ ↦ 1
  have hAm : ∀ i, i ∈ s → MeasurableSet[m] (A i) :=
    fun i hi ↦ h𝓖 i _ (hA i hi)
  have hOneInt : Integrable oneFun μ := integrable_const 1
  have hCondExpOne : μ[oneFun | m] = oneFun := condExp_const hm 1
  have hCond (B : Set Ω) (hB : MeasurableSet[m] B) :
      μ[B.indicator oneFun | m] =ᵐ[μ] B.indicator oneFun := by
    simpa only [hCondExpOne] using condExp_indicator hOneInt hB
  have hInter := hCond _ (s.measurableSet_biInter hAm)
  have hProd :
      (∏ i ∈ s, μ[(A i).indicator oneFun | m]) =ᵐ[μ] (⋂ i ∈ s, A i).indicator oneFun := by
    have hCondAll :
        ∀ᵐ ω ∂μ, ∀ i ∈ s, (μ[(A i).indicator oneFun | m]) ω = (A i).indicator oneFun ω := by
      simp_rw [← Finset.mem_coe]
      rw [ae_ball_iff (Finset.countable_toSet s)]
      exact fun i hi ↦ hCond (A i) (hAm i hi)
    filter_upwards [hCondAll] with ω hω
    calc
      (∏ i ∈ s, μ[(A i).indicator oneFun | m]) ω = ∏ i ∈ s, (A i).indicator oneFun ω := by
        rw [Finset.prod_apply]
        exact Finset.prod_congr rfl fun i hi ↦ hω i hi
      _ = (⋂ i ∈ s, A i).indicator (∏ i ∈ s, oneFun) ω := by
        simpa [Finset.prod_apply] using congrFun (prod_indicator s A (fun _ ↦ oneFun)) ω
      _ = (⋂ i ∈ s, A i).indicator oneFun ω := by
        by_cases hω' : ω ∈ ⋂ i ∈ s, A i <;> simp [oneFun, hω']
  exact hInter.trans hProd.symm

/-- In a conditionally independent family of sub-`σ`-algebras, every finite intersection event
has factorizing conditional probability. -/
theorem condProb_biInter_ae_eq_prod
    (h𝓖 : IsConditionallyIndependent (mΩ := mΩ) m 𝓖 μ)
    (s : Finset ι) {A : ι → Set Ω} (hA : ∀ i, i ∈ s → MeasurableSet[𝓖 i] (A i)) :
    μ⟦⋂ i ∈ s, A i | m⟧ =ᵐ[μ] ∏ i ∈ s, μ⟦A i | m⟧ :=
  h𝓖.2.2 s hA

/-- In a conditionally independent family, the conditioning `σ`-algebra is a
sub-`σ`-algebra of the ambient one. -/
theorem le_ambient
    (h𝓖 : IsConditionallyIndependent (mΩ := mΩ) m 𝓖 μ) :
    m ≤ mΩ :=
  h𝓖.1

/-- In a conditionally independent family, each `𝓖 i` is a sub-`σ`-algebra of the
ambient one. -/
theorem le_ambient_right
    (h𝓖 : IsConditionallyIndependent (mΩ := mΩ) m 𝓖 μ) (i : ι) :
    𝓖 i ≤ mΩ :=
  h𝓖.2.1 i

/-- For a finite measure, a Bool-indexed family is conditionally independent if and only if
the conditioning and both branch sigma-algebras lie below the ambient sigma-algebra and
conditional probabilities of a false-branch event and a true-branch event factor almost surely. -/
theorem bool_iff {G : Bool → MeasurableSpace Ω} :
    IsConditionallyIndependent m G μ ↔
      m ≤ mΩ ∧ G false ≤ mΩ ∧ G true ≤ mΩ ∧
        ∀ {S U : Set Ω}, MeasurableSet[G false] S → MeasurableSet[G true] U →
          μ⟦S ∩ U | m⟧ =ᵐ[μ] μ⟦S | m⟧ * μ⟦U | m⟧ := by
  constructor
  · intro h
    refine ⟨h.le_ambient, h.le_ambient_right false, h.le_ambient_right true, ?_⟩
    intro S U hS hU
    have hPair := h.condProb_biInter_ae_eq_prod ({false, true} : Finset Bool)
      (A := fun b ↦ if b then U else S) (by
        intro b _
        cases b
        · simpa using hS
        · simpa using hU)
    rw [biInter_bool_pair] at hPair
    simpa using hPair
  · rintro ⟨hm, hFalse, hTrue, hPair⟩
    refine ⟨hm, ?_, ?_⟩
    · intro b
      cases b
      · exact hFalse
      · exact hTrue
    · intro s A hA
      rcases finset_bool_cases s with rfl | rfl | rfl | rfl
      · convert Filter.EventuallyEq.of_eq (condExp_const (μ := μ) hm (1 : ℝ)) using 1 <;>
          (try simp) <;> rfl
      · simp
      · simp
      · rw [biInter_bool_pair]
        simpa using hPair (hA false (by simp)) (hA true (by simp))

end IsConditionallyIndependent

namespace IsConditionallyIndependentFun

/-- In a conditionally independent family of random variables, each coordinate is measurable. -/
theorem measurable
    (hX : IsConditionallyIndependentFun (mΩ := mΩ) m X μ) (i : ι) :
    Measurable[mΩ] (X i) :=
  hX.1 i

/-- In a conditionally independent family of random variables, the conditioning `σ`-algebra is a
sub-`σ`-algebra of the ambient one. -/
theorem le_ambient
    (hX : IsConditionallyIndependentFun (mΩ := mΩ) m X μ) :
    m ≤ mΩ :=
  hX.2.1

/-- A conditionally independent family of random variables generates a conditionally independent
family of sub-`σ`-algebras. -/
theorem isConditionallyIndependent
    (hX : IsConditionallyIndependentFun (mΩ := mΩ) m X μ) :
    IsConditionallyIndependent (mΩ := mΩ) m
      (fun i ↦ MeasurableSpace.comap (X i) inferInstance) μ :=
  hX.2

/-- In a conditionally independent family of random variables, the conditional probability of
every finite joint event factors as the product of the coordinate conditional probabilities. -/
theorem condProb_preimage_biInter_ae_eq_prod
    (hX : IsConditionallyIndependentFun (mΩ := mΩ) m X μ)
    (s : Finset ι) {t : ι → Set E} (ht : ∀ i, i ∈ s → MeasurableSet (t i)) :
    μ⟦⋂ i ∈ s, X i ⁻¹' t i | m⟧ =ᵐ[μ] ∏ i ∈ s, μ⟦X i ⁻¹' t i | m⟧ :=
  hX.isConditionallyIndependent.condProb_biInter_ae_eq_prod s (fun i hi ↦ ⟨t i, ht i hi, rfl⟩)

/-- Injectively reindexing a conditionally independent family preserves conditional independence
under the same measure and conditioning σ-algebra. -/
theorem comp_embedding {κ : Type*}
    (hX : IsConditionallyIndependentFun m X μ) (u : κ ↪ ι) :
    IsConditionallyIndependentFun m (fun k ↦ X (u k)) μ := by
  classical
  refine ⟨fun k ↦ hX.measurable (u k), hX.le_ambient,
    fun k ↦ (hX.measurable (u k)).comap_le, ?_⟩
  intro s A hA
  let B : ι → Set Ω := fun i ↦
    if hi : i ∈ Set.range u then A ((Equiv.ofInjective u u.injective).symm ⟨i, hi⟩)
    else Set.univ
  have hBu (k : κ) : B (u k) = A k := by
    simp only [B, dite_eq_left (Set.mem_range_self k), Equiv.ofInjective_symm_apply]
  have hB : ∀ i, i ∈ s.map u →
      MeasurableSet[MeasurableSpace.comap (X i) inferInstance] (B i) := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
    rw [hBu]
    exact hA k hk
  have hInter : (⋂ i ∈ s.map u, B i) = ⋂ k ∈ s, A k := by
    ext ω
    simp only [Set.mem_iInter]
    constructor
    · intro h k hk
      simpa only [hBu] using h (u k) (Finset.mem_map.mpr ⟨k, hk, rfl⟩)
    · intro h i hi
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
      simpa only [hBu] using h k hk
  have hFactor := hX.isConditionallyIndependent.condProb_biInter_ae_eq_prod (s.map u) hB
  rw [hInter, Finset.prod_map] at hFactor
  simpa only [hBu] using hFactor

end IsConditionallyIndependentFun

namespace IsConditionallyIdentDistrib

/-- In a conditionally identically distributed family, each coordinate is measurable. -/
theorem measurable
    (hX : IsConditionallyIdentDistrib (mΩ := mΩ) m X μ) (i : ι) :
    Measurable[mΩ] (X i) :=
  hX.2.1 i

/-- In a conditionally identically distributed family, the conditioning `σ`-algebra is a
sub-`σ`-algebra of the ambient one. -/
theorem le_ambient
    (hX : IsConditionallyIdentDistrib (mΩ := mΩ) m X μ) :
    m ≤ mΩ :=
  hX.1

/-- In a conditionally identically distributed family, the conditional probabilities of the
measurable events `{X i ∈ s}` and `{X j ∈ s}` agree almost surely for every measurable set `s`. -/
theorem condProb_preimage_ae_eq
    (hX : IsConditionallyIdentDistrib (mΩ := mΩ) m X μ)
    (i j : ι) {s : Set E} (hs : MeasurableSet s) :
    μ⟦X i ⁻¹' s | m⟧ =ᵐ[μ] μ⟦X j ⁻¹' s | m⟧ :=
  hX.2.2 i j s hs

end IsConditionallyIdentDistrib

namespace IsConditionallyIID

/-- In a conditionally i.i.d. family, each coordinate is measurable. -/
theorem measurable
    (hX : IsConditionallyIID (mΩ := mΩ) m X μ) (i : ι) :
    Measurable[mΩ] (X i) :=
  hX.1.measurable i

/-- In a conditionally i.i.d. family, the conditioning `σ`-algebra is a sub-`σ`-algebra of the
ambient one. -/
theorem le_ambient
    (hX : IsConditionallyIID (mΩ := mΩ) m X μ) :
    m ≤ mΩ :=
  hX.1.2.1

/-- Forgetting the identical-distribution half of conditional i.i.d. leaves conditional
independence. -/
theorem isConditionallyIndependentFun
    (hX : IsConditionallyIID (mΩ := mΩ) m X μ) :
    IsConditionallyIndependentFun (mΩ := mΩ) m X μ :=
  hX.1

/-- Forgetting the independence half of conditional i.i.d. leaves conditional identical
distribution. -/
theorem isConditionallyIdentDistrib
    (hX : IsConditionallyIID (mΩ := mΩ) m X μ) :
    IsConditionallyIdentDistrib (mΩ := mΩ) m X μ :=
  hX.2

/-- Injectively reindexing a conditionally i.i.d. family preserves conditional independence
and conditional identical distribution under the same measure and conditioning σ-algebra. -/
theorem comp_embedding {κ : Type*} (hX : IsConditionallyIID m X μ) (u : κ ↪ ι) :
    IsConditionallyIID m (fun k ↦ X (u k)) μ := by
  refine ⟨hX.isConditionallyIndependentFun.comp_embedding u, ?_⟩
  have hIdent := hX.isConditionallyIdentDistrib
  exact ⟨hIdent.le_ambient, fun k ↦ hIdent.measurable (u k),
    fun i j _ hs ↦ hIdent.condProb_preimage_ae_eq (u i) (u j) hs⟩

end IsConditionallyIID

end Basic

section StandardBorel

variable [StandardBorelSpace Ω]
variable (hm : m ≤ mΩ)
variable {𝓖 : ι → MeasurableSpace Ω} (h𝓖m : ∀ i, 𝓖 i ≤ mΩ)
variable {X : ι → Ω → E} {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]

namespace IsConditionallyIndependent

include h𝓖m

/-- On a standard Borel space, if the conditioning and family `σ`-algebras lie below the
ambient one, conditional finite-event factorization is equivalent to independence with
respect to the conditional expectation kernel. -/
theorem iff_iCondIndep :
    IsConditionallyIndependent (mΩ := mΩ) m 𝓖 μ ↔ ProbabilityTheory.iCondIndep m hm 𝓖 μ :=
  ⟨fun h ↦ (ProbabilityTheory.iCondIndep_iff m hm 𝓖 h𝓖m μ).2 h.2.2,
    fun h ↦ ⟨hm, h𝓖m, (ProbabilityTheory.iCondIndep_iff m hm 𝓖 h𝓖m μ).1 h⟩⟩

/-- On a standard Borel space, a conditionally independent family of sub-`σ`-algebras is
independent with respect to the conditional expectation kernel when the conditioning
and family `σ`-algebras lie below the ambient one. -/
theorem iCondIndep
    (h𝓖 : IsConditionallyIndependent (mΩ := mΩ) m 𝓖 μ) :
    ProbabilityTheory.iCondIndep m hm 𝓖 μ :=
  (iff_iCondIndep (mΩ := mΩ) hm h𝓖m).1 h𝓖

end IsConditionallyIndependent

namespace IsConditionallyIndependentFun

/-- On a standard Borel space, given a sub-`σ`-algebra, conditional independence of a family
of random variables is equivalent to coordinate measurability and independence with respect
to the conditional expectation kernel. -/
theorem iff_measurable_iCondIndepFun :
    IsConditionallyIndependentFun (mΩ := mΩ) m X μ ↔
      (∀ i, Measurable[mΩ] (X i)) ∧ ProbabilityTheory.iCondIndepFun m hm X μ := by
  have hComap :=
    ProbabilityTheory.iCondIndepFun_iff_iCondIndep m hm (fun _ : ι ↦ ‹MeasurableSpace E›) X μ
  exact ⟨fun hX ↦
      ⟨hX.1, hComap.2 <|
        (IsConditionallyIndependent.iff_iCondIndep (mΩ := mΩ) hm (fun i ↦ (hX.1 i).comap_le)).1 hX.2⟩,
    fun hX ↦
      ⟨hX.1, (IsConditionallyIndependent.iff_iCondIndep (mΩ := mΩ) hm (fun i ↦ (hX.1 i).comap_le)).2 <|
        hComap.1 hX.2⟩⟩

/-- On a standard Borel space, a family of random variables conditionally independent given
a sub-`σ`-algebra is independent with respect to the corresponding conditional expectation kernel. -/
theorem iCondIndepFun
    (hX : IsConditionallyIndependentFun (mΩ := mΩ) m X μ) :
    ProbabilityTheory.iCondIndepFun m hm X μ :=
  ((iff_measurable_iCondIndepFun (mΩ := mΩ) hm).1 hX).2

/-- On a standard Borel space, the `σ`-algebras generated by a family of conditionally independent
random variables are independent with respect to the conditional expectation kernel for the
conditioning sub-`σ`-algebra. -/
theorem iCondIndep
    (hX : IsConditionallyIndependentFun (mΩ := mΩ) m X μ) :
    ProbabilityTheory.iCondIndep m hm (fun i ↦ MeasurableSpace.comap (X i) inferInstance) μ :=
  (ProbabilityTheory.iCondIndepFun_iff_iCondIndep m hm
    (fun _ : ι ↦ ‹MeasurableSpace E›) X μ).1 (hX.iCondIndepFun hm)

end IsConditionallyIndependentFun

namespace IsConditionallyIID

/-- On a standard Borel space, a family that is conditionally i.i.d. given a sub-`σ`-algebra
is independent with respect to the corresponding conditional expectation kernel. -/
theorem iCondIndepFun
    (hX : IsConditionallyIID (mΩ := mΩ) m X μ) :
    ProbabilityTheory.iCondIndepFun m hm X μ :=
  hX.1.iCondIndepFun hm

/-- On a standard Borel space, the `σ`-algebras generated by a conditionally i.i.d. family are
independent with respect to the conditional expectation kernel for the conditioning sub-`σ`-algebra. -/
theorem iCondIndep
    (hX : IsConditionallyIID (mΩ := mΩ) m X μ) :
    ProbabilityTheory.iCondIndep m hm (fun i ↦ MeasurableSpace.comap (X i) inferInstance) μ :=
  hX.1.iCondIndep hm

end IsConditionallyIID

end StandardBorel

namespace ProbabilityTheory

/-- For a finite measure, if each `A i` lies below the conditioning `σ`-algebra `𝓕`,
then the conditional probability of every finite intersection of `A i`-measurable events
equals the product of their conditional probabilities almost surely. -/
theorem condProb_biInter_ae_eq_prod_of_le
    {𝓕 : MeasurableSpace Ω} (h𝓕 : 𝓕 ≤ mΩ)
    (A : ι → MeasurableSpace Ω) (hA : ∀ i, A i ≤ 𝓕)
    (P : @Measure Ω mΩ) [IsFiniteMeasure P] (s : Finset ι) {E : ι → Set Ω}
    (hE : ∀ i, i ∈ s → MeasurableSet[A i] (E i)) :
    P⟦⋂ i ∈ s, E i | 𝓕⟧ =ᵐ[P] ∏ i ∈ s, P⟦E i | 𝓕⟧ :=
  IsConditionallyIndependent.condProb_biInter_ae_eq_prod (mΩ := mΩ)
    (IsConditionallyIndependent.of_le (mΩ := mΩ) (μ := P) h𝓕 hA) s hE

/-- On a standard Borel space with a finite measure, a family of sub-`σ`-algebras
contained in the conditioning `σ`-algebra is independent with respect to the conditional
expectation kernel. -/
theorem iCondIndep_of_le [StandardBorelSpace Ω]
    {𝓕 : MeasurableSpace Ω} (h𝓕 : 𝓕 ≤ mΩ)
    (A : ι → MeasurableSpace Ω) (hA : ∀ i, A i ≤ 𝓕)
    (P : @Measure Ω mΩ) [IsFiniteMeasure P] :
    iCondIndep 𝓕 h𝓕 A P :=
  IsConditionallyIndependent.iCondIndep (mΩ := mΩ) h𝓕 (fun i ↦ (hA i).trans h𝓕)
    (IsConditionallyIndependent.of_le (mΩ := mΩ) (μ := P) h𝓕 hA)

/-- The conditional probability of a measurable event given the trivial `σ`-algebra
is everywhere equal to its real-valued probability. -/
private theorem condProb_bot_eq_const {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : Set Ω} (hs : MeasurableSet s) :
    μ⟦s | (⊥ : MeasurableSpace Ω)⟧ = fun _ ↦ μ.real s := by
  let f : Ω → ℝ := s.indicator (fun _ ↦ 1)
  calc
    μ[f | (⊥ : MeasurableSpace Ω)] = (fun _ ↦ ∫ x, f x ∂μ) := condExp_bot f
    _ = fun _ ↦ μ.real s := by
      ext ω
      exact integral_indicator_one hs

/-- An independent family of sub-`σ`-algebras is conditionally independent given
the trivial `σ`-algebra. -/
theorem iIndep.isConditionallyIndependent_bot {μ : Measure Ω}
    {m : ι → MeasurableSpace Ω} (hm : ∀ i, m i ≤ mΩ) (h_indep : iIndep m μ) :
    @IsConditionallyIndependent Ω ι mΩ ⊥ m μ
      ⟨by rw [h_indep.isProbabilityMeasure.measure_univ]; exact ENNReal.one_lt_top⟩ := by
  refine ⟨bot_le, hm, ?_⟩
  intro s f hf
  have h_inter :
      μ⟦⋂ i ∈ s, f i | (⊥ : MeasurableSpace Ω)⟧ = fun _ ↦ μ.real (⋂ i ∈ s, f i) :=
    @condProb_bot_eq_const Ω mΩ μ h_indep.isProbabilityMeasure _
      (s.measurableSet_biInter fun i hi ↦ hm i _ (hf i hi))
  have h_term :
      ∀ i ∈ s, μ⟦f i | (⊥ : MeasurableSpace Ω)⟧ = fun _ ↦ μ.real (f i) := by
    intro i hi
    exact @condProb_bot_eq_const Ω mΩ μ h_indep.isProbabilityMeasure _ (hm i _ (hf i hi))
  have h_indep_real : μ.real (⋂ i ∈ s, f i) = ∏ i ∈ s, μ.real (f i) := by
    simpa only [measureReal_def, ENNReal.toReal_prod] using
      congrArg ENNReal.toReal (h_indep.meas_biInter hf)
  have h_prod :
      ∏ i ∈ s, μ⟦f i | (⊥ : MeasurableSpace Ω)⟧ = fun _ ↦ ∏ i ∈ s, μ.real (f i) := by
    ext ω
    rw [Finset.prod_apply]
    exact Finset.prod_congr rfl fun i hi ↦ congrFun (h_term i hi) ω
  exact Filter.EventuallyEq.of_eq <|
    calc
      μ⟦⋂ i ∈ s, f i | (⊥ : MeasurableSpace Ω)⟧ = fun _ ↦ μ.real (⋂ i ∈ s, f i) := h_inter
      _ = fun _ ↦ ∏ i ∈ s, μ.real (f i) := by rw [h_indep_real]
      _ = ∏ i ∈ s, μ⟦f i | (⊥ : MeasurableSpace Ω)⟧ := h_prod.symm

/-- On a standard Borel space, an independent family of sub-`σ`-algebras is independent
with respect to the conditional expectation kernel given the trivial `σ`-algebra. -/
theorem iIndep.iCondIndep_bot [StandardBorelSpace Ω] {μ : Measure Ω}
    {m : ι → MeasurableSpace Ω} (hm : ∀ i, m i ≤ mΩ) (h_indep : iIndep m μ) :
    @iCondIndep Ω ι ⊥ mΩ ‹StandardBorelSpace Ω› bot_le m μ
      ⟨by rw [h_indep.isProbabilityMeasure.measure_univ]; exact ENNReal.one_lt_top⟩ := by
  have h_finite : IsFiniteMeasure μ :=
    ⟨by rw [h_indep.isProbabilityMeasure.measure_univ]; exact ENNReal.one_lt_top⟩
  exact @IsConditionallyIndependent.iCondIndep (Ω := Ω) (ι := ι) (m := ⊥) (mΩ := mΩ)
    (hm := bot_le) (𝓖 := m) (h𝓖m := hm) (μ := μ)
    ‹StandardBorelSpace Ω› h_finite (h_indep.isConditionallyIndependent_bot hm)

end ProbabilityTheory


/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
-/

module

public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.Instances.EReal.Lemmas
public import ReasLib.Analysis.Convex.MinimizingSequence
public import ReasLib.Analysis.Convex.ProperFunction

@[expose] public section

universe u

open Set Filter Metric
open scoped Topology

variable {E : Type u}

section

variable [NormedAddCommGroup E]

/-- A proper extended-real-valued function is coercive when its values tend to `∞` along the
filter `‖x‖ → ∞`. -/
class IsCoerciveExtendedRealFunction (f : E → EReal) : Prop
    extends IsProperExtendedRealFunction f where
  tendsto_top : Tendsto f (comap norm atTop) (𝓝 (⊤ : EReal))

section

variable [ProperSpace E] {f : E → EReal}

/-- On a proper normed group, a coercive extended-real-valued function tends to `∞` along the
cocompact filter. -/
theorem IsCoerciveExtendedRealFunction.tendsto_top_cocompact
    (hf : IsCoerciveExtendedRealFunction f) : Tendsto f (cocompact E) (𝓝 (⊤ : EReal)) := by
  simpa [comap_norm_atTop', cobounded_eq_cocompact] using hf.tendsto_top

/-- On a proper normed group, coercivity supplies a fact asserting convergence to `∞` along the
cocompact filter. -/
instance instFactTendstoTopCocompact [hf : IsCoerciveExtendedRealFunction f] :
    Fact (Tendsto f (cocompact E) (𝓝 (⊤ : EReal))) where
  out := hf.tendsto_top_cocompact

end

section

variable [ProperSpace E]

/-- A lower semicontinuous coercive extended-real-valued function on a proper normed group
attains its minimum on every closed set meeting its effective domain. -/
theorem attains_min_on_closed_set_of_coercive (f : E → EReal) {S : Set E}
    (hf : LowerSemicontinuous f) (hcoercive : IsCoerciveExtendedRealFunction f)
    (hS_closed : IsClosed S) (hS_dom : (S ∩ effective_domain f).Nonempty) :
    ∃ x ∈ S, IsMinOn f S x := by
  obtain ⟨x₀, hx₀S, hx₀dom⟩ := hS_dom
  have hx₀_top : f x₀ ≠ ⊤ := hx₀dom.ne
  have hx₀_bot : f x₀ ≠ ⊥ := hcoercive.ne_bot x₀
  have hx₀_eq : (((f x₀).toReal : ℝ) : EReal) = f x₀ := EReal.coe_toReal hx₀_top hx₀_bot
  have htop :
      ∀ᶠ x in cocompact E, (((f x₀).toReal : ℝ) : EReal) < f x :=
    (EReal.tendsto_nhds_top_iff_real.mp hcoercive.tendsto_top_cocompact) (f x₀).toReal
  have hbound : ∀ᶠ x in cocompact E ⊓ 𝓟 S, f x₀ ≤ f x := by
    filter_upwards [htop.filter_mono inf_le_left] with x hx
    exact (by simpa [hx₀_eq] using hx : f x₀ < f x).le
  rcases (hasBasis_cocompact.inf_principal S).eventually_iff.1 hbound with ⟨K, hK, hKf⟩
  let T : Set E := insert x₀ (K ∩ S)
  have hTS : T ⊆ S := insert_subset_iff.2 ⟨hx₀S, inter_subset_right⟩
  have hT_compact : IsCompact T := (hK.inter_right hS_closed).insert x₀
  obtain ⟨x, hxT, hxmin⟩ := (hf.lowerSemicontinuousOn T).exists_isMinOn (insert_nonempty x₀ _) hT_compact
  refine ⟨x, hTS hxT, ?_⟩
  intro y hyS
  by_cases hyK : y ∈ K
  · exact isMinOn_iff.mp hxmin y (Or.inr ⟨hyK, hyS⟩)
  · exact (isMinOn_iff.mp hxmin x₀ (Or.inl rfl)).trans (hKf ⟨hyK, hyS⟩)

end

end

section

variable {H : Type u} [SeminormedAddCommGroup H]

/-- The cobounded filter of a seminormed additive commutative group is countably generated
by the sets where the norm is at least a natural number. -/
instance Bornology.instIsCountablyGeneratedCobounded :
    (Bornology.cobounded H).IsCountablyGenerated := by
  let h :
      (atTop : Filter ℝ).HasCountableBasis (fun _ : ℕ ↦ True) fun n ↦ Set.Ici n :=
    atTop_hasCountableBasis_of_archimedean
  exact (HasBasis.cobounded_of_norm h.toHasBasis).isCountablyGenerated

/-- A real-valued functional on a seminormed additive commutative group is coercive when
its values tend to `atTop` along the cobounded filter. -/
def IsCoerciveRealFunction (J : H → ℝ) : Prop :=
  Tendsto J (Bornology.cobounded H) atTop

/-- A coercive functional sends every filter escaping to infinity in `H` to `atTop` in `ℝ`. -/
theorem IsCoerciveRealFunction.tendsto_comp {J : H → ℝ} (hJ : IsCoerciveRealFunction J)
    {α : Type*} {l : Filter α} {f : α → H} (hf : Tendsto f l (Bornology.cobounded H)) :
    Tendsto (fun a ↦ J (f a)) l atTop :=
  Filter.Tendsto.comp hJ hf

/-- A real-valued functional is coercive if and only if its values tend to infinity
along every sequence whose norms tend to infinity. -/
theorem isCoerciveRealFunction_iff {J : H → ℝ} :
    IsCoerciveRealFunction J ↔
      ∀ {f : ℕ → H},
        Tendsto (fun n ↦ ‖f n‖) atTop atTop → Tendsto (fun n ↦ J (f n)) atTop atTop := by
  rw [IsCoerciveRealFunction, tendsto_iff_seq_tendsto]
  constructor
  · intro hJ f hf
    simpa [Function.comp_def] using hJ f ((tendsto_norm_atTop_iff_cobounded).1 hf)
  · intro hJ f hf
    simpa [Function.comp_def] using hJ ((tendsto_norm_atTop_iff_cobounded).2 hf)

/-- If the values of a coercive real-valued function along a sequence are bounded above,
then the sequence is norm-bounded. -/
theorem exists_norm_le_of_coercive_of_bddAbove {J : H → ℝ} {f : ℕ → H}
    (hJ_coercive : IsCoerciveRealFunction J) (hJ_bdd : BddAbove (Set.range fun n ↦ J (f n))) :
    ∃ R, ∀ n, ‖f n‖ ≤ R := by
  obtain ⟨A, hA⟩ := hJ_bdd
  have hEventually : ∀ᶠ x in Bornology.cobounded H, A + 1 ≤ J x :=
    (tendsto_atTop.1 hJ_coercive) (A + 1)
  have hSublevel : Bornology.IsBounded {x | J x ≤ A} := by
    apply Bornology.isBounded_def.mpr
    filter_upwards [hEventually] with x hx
    exact not_le_of_gt ((lt_add_of_pos_right A zero_lt_one).trans_le hx)
  have hRange : Bornology.IsBounded (Set.range f) :=
    hSublevel.subset (Set.range_subset_iff.mpr fun n ↦ hA ⟨n, rfl⟩)
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hRange
  exact ⟨R, fun n ↦ hR (f n) (Set.mem_range_self n)⟩

end

/-- An extended-real-valued function on a bornological space tends to `+∞` along the
cobounded filter if and only if its sublevel set at every real threshold is bounded. -/
theorem EReal.tendsto_top_cobounded_iff_isBounded_realSublevelSet
    {X : Type u} [Bornology X] (f : X → EReal) :
    Tendsto f (Bornology.cobounded X) (nhds (⊤ : EReal)) ↔
      ∀ ξ : ℝ, Bornology.IsBounded (realSublevelSet f ξ) := by
  have hcompl (ξ : ℝ) :
      (realSublevelSet f ξ)ᶜ = {x : X | (ξ : EReal) < f x} := by
    ext x
    simp only [Set.mem_compl_iff, mem_realSublevelSet, Set.mem_setOf_eq, not_le]
  rw [EReal.tendsto_nhds_top_iff_real]
  constructor
  · intro hf ξ
    rw [Bornology.isBounded_def, hcompl]
    exact hf ξ
  · intro h ξ
    have hξ := Bornology.isBounded_def.mp (h ξ)
    rw [hcompl] at hξ
    exact hξ

namespace ERealFunction

variable {H : Type u} [SeminormedAddCommGroup H]

/-- An extended-real-valued function is coercive when its values tend to
`+∞` along every net for which `‖x‖ → +∞`. -/
abbrev Coercive (f : H → EReal) : Prop :=
  Filter.Tendsto f (Bornology.cobounded H) (nhds (⊤ : EReal))

/-- An extended-real-valued function is supercoercive when the quotient
`f x / ‖x‖` tends to `+∞` as `‖x‖ → +∞`. -/
abbrev Supercoercive (f : H → EReal) : Prop :=
  Filter.Tendsto (fun x ↦ f x / ‖x‖) (Bornology.cobounded H) (nhds (⊤ : EReal))

/-- Coercivity is equivalently convergence to `+∞` along the norm-at-infinity filter. -/
theorem coercive_iff_tendsto_norm_atTop (f : H → EReal) :
    Coercive f ↔
      Filter.Tendsto f (Filter.comap (fun x : H ↦ ‖x‖) Filter.atTop) (nhds (⊤ : EReal)) := by
  simp [Coercive, comap_norm_atTop]

/-- An extended-real-valued function on a seminormed additive commutative group is coercive
if and only if its sublevel set at every real threshold is bounded. -/
theorem coercive_iff_bounded_lowerLevelSet (f : H → EReal) :
    Coercive f ↔ ∀ ξ : ℝ, Bornology.IsBounded (realSublevelSet f ξ) :=
  EReal.tendsto_top_cobounded_iff_isBounded_realSublevelSet f

/-- Every minimizing sequence of a coercive extended-real-valued function on a seminormed
additive commutative group has bounded range. A real level above the infimum gives a bounded
sublevel set containing the tail of the sequence, and the finite prefix is also bounded. -/
theorem IsMinimizingSequence.isBounded_range_of_coercive
    {f : H → EReal} (hf : Coercive f) {x : ℕ → H} (hx : IsMinimizingSequence f x) :
    Bornology.IsBounded (Set.range x) := by
  have hinf : sInf (Set.range f) < ⊤ :=
    (sInf_le (Set.mem_range_self (x 0))).trans_lt (hx.lt_top 0)
  obtain ⟨ξ, hξ, _⟩ := EReal.exists_between_coe_real hinf
  exact hx.isBounded_range_of_bounded_realSublevelSet hξ
    ((coercive_iff_bounded_lowerLevelSet f).mp hf ξ)

/-- Supercoercivity is equivalently convergence of `x ↦ f x / ‖x‖` to `+∞` along the
norm-at-infinity filter. -/
theorem supercoercive_iff_tendsto_norm_atTop (f : H → EReal) :
    Supercoercive f ↔
      Filter.Tendsto (fun x ↦ f x / ‖x‖)
        (Filter.comap (fun x : H ↦ ‖x‖) Filter.atTop) (nhds (⊤ : EReal)) := by
  simp [Supercoercive, comap_norm_atTop]

/-- On a subsingleton seminormed additive group, every extended-real-valued function is coercive. -/
theorem coercive_of_subsingleton [Subsingleton H] (f : H → EReal) :
    Coercive f := by
  simp [Coercive]

/-- On a subsingleton seminormed additive group, every extended-real-valued function is supercoercive. -/
theorem supercoercive_of_subsingleton [Subsingleton H] (f : H → EReal) :
    Supercoercive f := by
  simp [Supercoercive]

/-- A supercoercive extended-real-valued function is coercive. -/
theorem coercive_of_supercoercive {f : H → EReal} (hf : Supercoercive f) :
    Coercive f := by
  change Filter.Tendsto f (Bornology.cobounded H) (nhds (⊤ : EReal))
  change Filter.Tendsto (fun x ↦ f x / ‖x‖) (Bornology.cobounded H) (nhds (⊤ : EReal)) at hf
  rw [EReal.tendsto_nhds_top_iff_real] at hf ⊢
  intro ξ
  have hnorm : ∀ᶠ x in Bornology.cobounded H, (1 : ℝ) ≤ ‖x‖ := by
    simpa using
      (eventually_cobounded_le_norm (1 : ℝ) :
        ∀ᶠ x in Bornology.cobounded H, (1 : ℝ) ≤ ‖x‖)
  by_cases hξ : 0 ≤ ξ
  · have hquot : ∀ᶠ x in Bornology.cobounded H, (ξ : EReal) < f x / ‖x‖ := hf ξ
    filter_upwards [hquot, hnorm] with x hxquot hxnorm
    have hnorm_pos : (0 : EReal) < ‖x‖ := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one hxnorm
    have hxmul : (ξ : EReal) * ‖x‖ < f x :=
      (EReal.lt_div_iff hnorm_pos (EReal.coe_ne_top ‖x‖)).1 hxquot
    have hxle : (ξ : EReal) ≤ (ξ : EReal) * ‖x‖ := by
      rw [← EReal.coe_mul]
      exact EReal.coe_le_coe (le_mul_of_one_le_right hξ hxnorm)
    exact lt_of_le_of_lt hxle hxmul
  · have hquot : ∀ᶠ x in Bornology.cobounded H, (0 : EReal) < f x / ‖x‖ := hf 0
    filter_upwards [hquot, hnorm] with x hxquot hxnorm
    have hnorm_pos : (0 : EReal) < ‖x‖ := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one hxnorm
    have hpos' : (0 : EReal) * ‖x‖ < f x :=
      (EReal.lt_div_iff hnorm_pos (EReal.coe_ne_top ‖x‖)).1 hxquot
    have hpos : (0 : EReal) < f x := by
      simpa using hpos'
    exact lt_trans (by exact_mod_cast not_le.mp hξ) hpos

end ERealFunction

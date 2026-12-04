/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
-/

module

public import Mathlib.Topology.Instances.EReal.Lemmas
public import ReasLib.Analysis.Convex.ProperFunction
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Sequences
public import ReasLib.Data.EReal.Function
public import Mathlib.Data.List.TFAE
import Mathlib.Tactic.TFAE
import ReasLib.Order.Minimizer

/-!
# Semicontinuity of extended-real-valued functions

Lower semicontinuity is equivalent to closedness of the epigraph at real heights
and to closedness of all real sublevel sets. The sequential counterparts use
sequentially closed sets and liminf inequalities along convergent sequences.
On sequential spaces, the sequence inequalities also characterize lower semicontinuity.

The module relates the neighborhood liminf to closures of real sublevel sets
and proves closure properties for finite positive weighted sums. It also gives
minimum-attainment results on compact sets and for proper functions with bounded
real sublevel sets on proper pseudometric spaces.
-/

universe u

/-- Coercing a real-valued lower semicontinuous function to extended real values preserves
lower semicontinuity. -/
public theorem lowerSemicontinuous_coe_real_toEReal {α : Type*} [TopologicalSpace α] {h : α → ℝ} :
    LowerSemicontinuous h → LowerSemicontinuous (fun x => (h x : EReal)) :=
  fun hh => continuous_coe_real_ereal.comp_lowerSemicontinuous hh EReal.coe_strictMono.monotone

/-- Lower semicontinuity of `Real → EReal` coercions implies lower semicontinuity of the real map. -/
public theorem lowerSemicontinuous_of_coe_real_toEReal {α : Type*} [TopologicalSpace α] {h : α → Real} :
    LowerSemicontinuous (fun x => (h x : EReal)) → LowerSemicontinuous h := by
  intro hh
  rw [lowerSemicontinuous_iff_isOpen_preimage] at hh ⊢
  intro r
  simpa [Set.preimage, EReal.coe_lt_coe_iff] using hh (r : EReal)

/-- An extended-real-valued function is upper semicontinuous at a point if and only if its
pointwise negation is lower semicontinuous there. -/
public theorem upperSemicontinuousAt_iff_lowerSemicontinuousAt_neg
    {X : Type u} [TopologicalSpace X] {f : X → EReal} {x : X} :
    UpperSemicontinuousAt f x ↔ LowerSemicontinuousAt (fun y ↦ -f y) x := by
  rw [upperSemicontinuousAt_iff, lowerSemicontinuousAt_iff]
  constructor
  · intro h y hy
    have hxy : f x < -y := EReal.lt_neg_comm.mp hy
    exact (h (-y) hxy).mono fun _ hz ↦ EReal.lt_neg_comm.mp hz
  · intro h y hy
    have hxy : -y < -f x := EReal.neg_lt_neg_iff.mpr hy
    exact (h (-y) hxy).mono fun _ hz ↦ EReal.neg_lt_neg_iff.mp hz

/-- At a point of upper semicontinuity where an extended-real-valued function is strictly below
a real threshold, the point lies in the interior of the corresponding weak sublevel set. -/
public theorem UpperSemicontinuousAt.mem_interior_realSublevelSet
    {X : Type u} [TopologicalSpace X] {f : X → EReal} {x : X} {r : ℝ}
    (hf : UpperSemicontinuousAt f x) (hx : f x < (r : EReal)) :
    x ∈ interior (realSublevelSet f r) := by
  rw [mem_interior_iff_mem_nhds]
  exact ((upperSemicontinuousAt_iff.mp hf) (r : EReal) hx).mono fun _ hy ↦
    mem_realSublevelSet.mpr hy.le

/-- If a real-valued function `f` is lower semicontinuous at `x` and `u` tends to `x` along
`F`, then `f x` is at most the extended-real liminf of `f ∘ u` along `F`. -/
public theorem LowerSemicontinuousAt.leLiminfEReal_of_tendsto {α ι : Type*} [TopologicalSpace α]
    {f : α → ℝ} {x : α} {u : ι → α} {F : Filter ι} (hf : LowerSemicontinuousAt f x)
    (hu : Filter.Tendsto u F (nhds x)) :
    (f x : EReal) ≤ Filter.liminf (fun i ↦ (f (u i) : EReal)) F := by
  -- Reduce the liminf comparison to eventual lower bounds below `f x`.
  rw [Filter.le_liminf_iff']
  intro y hy
  -- Choose a real threshold strictly between `y` and `f x`.
  obtain ⟨z, hyz, hzfx⟩ := EReal.lt_iff_exists_real_btwn.1 hy
  have hzfx' : z < f x := EReal.coe_lt_coe_iff.1 hzfx
  have hzEventually : ∀ᶠ x' in nhds x, z < f x' := (lowerSemicontinuousAt_iff.1 hf) z hzfx'
  -- Push the eventual lower bound forward along the convergent map `u`.
  filter_upwards [hu hzEventually] with i hi
  exact le_of_lt (hyz.trans (EReal.coe_lt_coe_iff.2 hi))

variable {E : Type u} [TopologicalSpace E]

/-- A continuous real-valued function is lower semicontinuous when viewed as an
`EReal`-valued function. -/
public theorem continuous_real_isClosed {f : E → ℝ} (hf : Continuous f) :
    LowerSemicontinuous (fun x ↦ (f x : EReal)) :=
  (continuous_coe_real_ereal.comp hf).lowerSemicontinuous

/-- A lower semicontinuous extended-real-valued function attains its minimum on a compact set
meeting its effective domain, with a minimizer in the effective domain. -/
public theorem exists_isMinOn_on_compact (f : E → EReal) (C : Set E)
    (h_lsc : LowerSemicontinuousOn f C)
    (hC : IsCompact C)
    (hCdom : (C ∩ effective_domain f).Nonempty) :
    ∃ x ∈ C ∩ effective_domain f, IsMinOn f C x := by
  obtain ⟨y, hyC, hy_dom⟩ := hCdom
  obtain ⟨x, hxC, hxmin⟩ := h_lsc.exists_isMinOn ⟨y, hyC⟩ hC
  refine ⟨x, ⟨hxC, ?_⟩, hxmin⟩
  exact lt_of_le_of_lt (isMinOn_iff.mp hxmin y hyC) hy_dom

/-- A lower semicontinuous extended-real-valued function on a Hausdorff space attains its
minimum on any compact set `C` that contains a point where `f` is strictly below `⊤`. -/
public theorem LowerSemicontinuous.ereal_exists_isMinOn_of_isCompact {X : Type u}
    [TopologicalSpace X] [T2Space X] {f : X → EReal} {C : Set X}
    (hf : LowerSemicontinuous f) (hC : IsCompact C)
    (hdom : (C ∩ { x | f x < ⊤ }).Nonempty) :
    ∃ x ∈ C, IsMinOn f C x := by
  obtain ⟨x, hxC, _⟩ := hdom
  exact (hf.lowerSemicontinuousOn C).exists_isMinOn ⟨x, hxC⟩ hC

/-- If an extended-real-valued function `f` is lower semicontinuous on a Hausdorff space and
a compact set `C` contains a point where `f` is strictly below `⊤`, some point of `C`
realizes the infimum of `f '' C`. -/
public theorem LowerSemicontinuous.ereal_exists_eq_sInf_image_of_isCompact {X : Type u}
    [TopologicalSpace X] [T2Space X] {f : X → EReal} {C : Set X}
    (hf : LowerSemicontinuous f) (hC : IsCompact C)
    (hdom : (C ∩ { x | f x < ⊤ }).Nonempty) :
    ∃ x ∈ C, f x = sInf (f '' C) := by
  obtain ⟨x, hxC, hmin⟩ := hf.ereal_exists_isMinOn_of_isCompact hC hdom
  exact ⟨x, hxC, _root_.IsMinOn.eq_sInf_image hxC hmin⟩

/-- A lower semicontinuous extended-real-valued function that avoids bottom on a compact set
has a real lower bound on that set. -/
public theorem exists_real_lower_bound_on_compact (f : E → EReal) (C : Set E)
    (h_lsc : LowerSemicontinuousOn f C)
    (h_ne_bot : ∀ x ∈ C, f x ≠ ⊥)
    (hC : IsCompact C) :
    ∃ m : ℝ, ∀ x ∈ C, (m : EReal) ≤ f x := by
  by_cases hCne : C.Nonempty
  · obtain ⟨x, hxC, hxmin⟩ := h_lsc.exists_isMinOn hCne hC
    by_cases hx_top : f x = ⊤
    · refine ⟨0, ?_⟩
      intro y hyC
      have hxy : f x ≤ f y := isMinOn_iff.mp hxmin y hyC
      have hy_top : f y = ⊤ := by simpa [hx_top] using hxy
      simp [hy_top]
    · refine ⟨(f x).toReal, ?_⟩
      intro y hyC
      have hxcoe : ((f x).toReal : EReal) = f x := EReal.coe_toReal hx_top (h_ne_bot x hxC)
      simpa [hxcoe] using isMinOn_iff.mp hxmin y hyC
  · refine ⟨0, ?_⟩
    intro x hxC
    exact (hCne ⟨x, hxC⟩).elim

section

variable {E : Type u} [PseudoMetricSpace E] [ProperSpace E]

/-- A proper lower-semicontinuous extended-real-valued function on a proper pseudometric space,
whose real sublevel sets are all bounded, attains its minimum on `univ`. The minimizer can be
chosen in the effective domain. -/
public theorem exists_isMinOn_univ_of_bounded_real_sublevelSets (f : E → EReal)
    (hproper : IsProperExtendedRealFunction f) (h_lsc : LowerSemicontinuous f)
    (hlevel : ∀ a : ℝ, Bornology.IsBounded {x | f x ≤ (a : EReal)}) :
    ∃ x ∈ effective_domain f, IsMinOn f Set.univ x := by
  obtain ⟨x₀, hx₀⟩ := hproper.effective_domain_nonempty
  have hx₀_eq : (((f x₀).toReal : ℝ) : EReal) = f x₀ :=
    EReal.coe_toReal hx₀.ne (hproper.ne_bot x₀)
  let C : Set E := {x | f x ≤ (((f x₀).toReal : ℝ) : EReal)}
  have hC_closed : IsClosed C := by
    simpa [C] using!
      h_lsc.isClosed_preimage (((f x₀).toReal : ℝ) : EReal)
  have hC_bounded : Bornology.IsBounded C := by
    simpa [C] using hlevel (f x₀).toReal
  have hC_compact : IsCompact C := Metric.isCompact_of_isClosed_isBounded hC_closed hC_bounded
  have hx₀C : x₀ ∈ C := by
    simp [C, hx₀_eq]
  obtain ⟨x, hxC, hxmin⟩ :=
    exists_isMinOn_on_compact f C (h_lsc.lowerSemicontinuousOn C) hC_compact ⟨x₀, hx₀C, hx₀⟩
  refine ⟨x, hxC.2, ?_⟩
  intro y _
  by_cases hyC : y ∈ C
  · exact isMinOn_iff.mp hxmin y hyC
  · have hlt : (((f x₀).toReal : ℝ) : EReal) < f y := by
      exact lt_of_not_ge (by simpa [C] using hyC)
    exact hxC.1.trans hlt.le

end

@[expose] public section

/-- An extended-real-valued function that is continuous on its effective domain is lower
semicontinuous if that domain is closed. -/
theorem lowerSemicontinuous_of_continuousOn_effective_domain (f : E → EReal)
    (h_cont : ContinuousOn f (effective_domain f))
    (h_closed : IsClosed (effective_domain f)) :
    LowerSemicontinuous f := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun a ↦ ?_
  by_cases ha : a = ⊤
  · simp [ha]
  · obtain ⟨v, hv_closed, hv_eq⟩ :=
      lowerSemicontinuousOn_iff_preimage_Iic.1
        h_cont.lowerSemicontinuousOn a
    have h_eq : f ⁻¹' Set.Iic a = effective_domain f ∩ v := by
      calc
        f ⁻¹' Set.Iic a = effective_domain f ∩ (f ⁻¹' Set.Iic a) := by
          symm
          exact Set.inter_eq_right.mpr (preimage_Iic_subset_effective_domain ha)
        _ = effective_domain f ∩ v := hv_eq
    rw [h_eq]
    exact h_closed.inter hv_closed

open Set

section

variable {X : Type u} [TopologicalSpace X]

/-- If every real-threshold sublevel set of an extended-real-valued function is closed,
then every extended-real-threshold sublevel set is closed. -/
lemma isClosed_erealSublevelSet_of_isClosed_realSublevelSets {f : X → EReal}
    (h : ∀ a : ℝ, IsClosed (f ⁻¹' Iic (a : EReal))) :
    ∀ b : EReal, IsClosed (f ⁻¹' Iic b) := by
  -- Split the threshold into `⊥`, a real value, or `⊤`.
  refine EReal.rec ?_ (fun a ↦ h a) ?_
  · -- The bottom sublevel is an intersection of the real sublevels.
    rw [preimage_Iic_bot_eq_iInter_realSublevelSets]
    exact isClosed_iInter h
  · -- The top sublevel is all of `X`.
    simp

/-- If the real-height epigraph of an extended-real-valued function is closed, then each
real-threshold sublevel set is closed. -/
lemma isClosed_realSublevelSet_of_isClosed_realEpigraph {f : X → EReal}
    (hEpi : IsClosed (realEpigraph f)) (a : ℝ) :
    IsClosed (f ⁻¹' Iic (a : EReal)) := by
  -- Pull back the real epigraph along the constant-height section map `x ↦ (x, a)`.
  have hcont : Continuous (fun x : X ↦ (x, a)) :=
    continuous_id.prodMk continuous_const
  simpa [realEpigraph] using! hEpi.preimage hcont

/-- A function `f : X → EReal` is lower semicontinuous exactly when its real epigraph is closed. -/
theorem lowerSemicontinuous_iff_isClosed_real_epigraph (f : X → EReal) :
    LowerSemicontinuous f ↔ IsClosed (realEpigraph f) := by
  constructor
  · intro hf
    -- Pull back the canonical closed epigraph along the height inclusion `ℝ → EReal`.
    have hClosed :
        IsClosed {p : X × EReal | f p.1 ≤ p.2} :=
      (lowerSemicontinuous_iff_isClosed_epigraph (f := f)).1 hf
    have hcont : Continuous (fun p : X × ℝ ↦ (p.1, (p.2 : EReal))) :=
      continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd)
    simpa [realEpigraph_eq_preimage_epigraph] using hClosed.preimage hcont
  · intro hReal
    -- Recover the real sublevel sets as closed sections of the real epigraph.
    refine (lowerSemicontinuous_iff_isClosed_preimage).2 ?_
    exact isClosed_erealSublevelSet_of_isClosed_realSublevelSets
      (fun a ↦ isClosed_realSublevelSet_of_isClosed_realEpigraph hReal a)

/-- A lower semicontinuous extended-real-valued function has a closed real-height epigraph. -/
alias ⟨LowerSemicontinuous.isClosed_real_epigraph, _⟩
  := lowerSemicontinuous_iff_isClosed_real_epigraph

/-- An extended-real-valued function with a closed real-height epigraph is lower semicontinuous. -/
alias ⟨_, isClosed_real_epigraph_iff_lowerSemicontinuous⟩
  := lowerSemicontinuous_iff_isClosed_real_epigraph

/-- A function `f : X → EReal` is lower semicontinuous exactly when all of its real sublevel sets
are closed. -/
theorem lowerSemicontinuous_iff_isClosed_real_sublevelSets (f : X → EReal) :
    LowerSemicontinuous f ↔ ∀ a : ℝ, IsClosed (f ⁻¹' Iic (a : EReal)) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  constructor
  · intro hf a
    -- Restrict the closed-preimage characterization to real thresholds.
    exact hf (a : EReal)
  · intro h
    -- Upgrade the real-threshold hypothesis to all `EReal` thresholds.
    exact isClosed_erealSublevelSet_of_isClosed_realSublevelSets h

/-- For an extended-real-valued function, lower semicontinuity, closedness of the real-height
epigraph, and closedness of every real-threshold sublevel set are equivalent. -/
theorem ereal_lowerSemicontinuous_tfae (f : X → EReal) :
    List.TFAE
      [LowerSemicontinuous f,
        IsClosed (realEpigraph f),
        ∀ a : ℝ, IsClosed (f ⁻¹' Iic (a : EReal))] := by
  -- Use lower semicontinuity as the pivot proposition for the three-way equivalence.
  refine List.tfae_of_forall (LowerSemicontinuous f)
    [LowerSemicontinuous f,
      IsClosed (realEpigraph f),
      ∀ a : ℝ, IsClosed (f ⁻¹' Iic (a : EReal))] ?_
  intro a ha
  simp only [List.mem_cons] at ha
  rcases ha with rfl | ha
  · rfl
  · rcases ha with rfl | ha
    · exact (lowerSemicontinuous_iff_isClosed_real_epigraph f).symm
    · rcases ha with rfl | ha
      · exact (lowerSemicontinuous_iff_isClosed_real_sublevelSets f).symm
      · cases ha


open Filter

private lemma seq_lower_semicontinuous_implies_real_epigraph_seq_closed
    (f : X → EReal)
    (hseq : ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄, Tendsto u atTop (nhds x) →
      f x ≤ liminf (fun n ↦ f (u n)) atTop) :
    IsSeqClosed (realEpigraph f) := by
  intro u p hu_mem hu_tendsto
  have hfst : Tendsto (fun n ↦ (u n).1) atTop (nhds p.1) := by
    simpa only [Function.comp_def] using (continuous_fst.tendsto p).comp hu_tendsto
  have hsnd : Tendsto (fun n ↦ (u n).2) atTop (nhds p.2) := by
    simpa only [Function.comp_def] using (continuous_snd.tendsto p).comp hu_tendsto
  have hsnd_ereal : Tendsto (fun n ↦ ((u n).2 : EReal)) atTop (nhds (p.2 : EReal)) := by
    exact (continuous_coe_real_ereal.tendsto p.2).comp hsnd
  have hlimsnd : liminf (fun n ↦ ((u n).2 : EReal)) atTop = (p.2 : EReal) := by
    simpa using Filter.Tendsto.liminf_eq hsnd_ereal
  have hlim_le :
      liminf (fun n ↦ f ((u n).1)) atTop ≤ liminf (fun n ↦ ((u n).2 : EReal)) atTop := by
    refine Filter.liminf_le_liminf <| Filter.Eventually.of_forall fun n ↦ ?_
    exact mem_realEpigraph.mp (hu_mem n)
  calc
    f p.1 ≤ liminf (fun n ↦ f ((u n).1)) atTop := hseq hfst
    _ ≤ liminf (fun n ↦ ((u n).2 : EReal)) atTop := hlim_le
    _ = (p.2 : EReal) := hlimsnd

private lemma real_epigraph_seq_closed_implies_lower_level_set_seq_closed
    (f : X → EReal)
    (hEpi : IsSeqClosed (realEpigraph f)) :
    ∀ ξ : ℝ, IsSeqClosed (realSublevelSet f ξ) := by
  intro ξ u x hu_mem hu_tendsto
  have hprod_mem : ∀ n, (u n, ξ) ∈ realEpigraph f := by
    intro n
    simpa using hu_mem n
  have hprod_tendsto : Tendsto (fun n ↦ (u n, ξ)) atTop (nhds (x, ξ)) := by
    exact Filter.Tendsto.prodMk_nhds hu_tendsto tendsto_const_nhds
  simpa using hEpi hprod_mem hprod_tendsto

private lemma subseq_mem_lower_level_set_of_liminf_lt
    (f : X → EReal) {u : ℕ → X} {x : X} {ξ : ℝ}
    (hu : Tendsto u atTop (nhds x))
    (hξ : liminf (fun n ↦ f (u n)) atTop < (ξ : EReal)) :
    ∃ ns : ℕ → ℕ, Tendsto (fun n ↦ u (ns n)) atTop (nhds x) ∧
      ∀ n, f (u (ns n)) ≤ (ξ : EReal) := by
  let p : X → Prop := fun y ↦ f y < (ξ : EReal)
  have hfreq : ∃ᶠ n in atTop, p (u n) := by
    exact Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hξ
  obtain ⟨ns, hns_tendsto, hns_mem⟩ := Filter.subseq_forall_of_frequently hu hfreq
  exact ⟨ns, hns_tendsto, fun n ↦ le_of_lt (hns_mem n)⟩

private lemma lower_level_set_seq_closed_implies_seq_lower_semicontinuous
    (f : X → EReal)
    (hLevel : ∀ ξ : ℝ, IsSeqClosed (realSublevelSet f ξ)) :
    ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄, Tendsto u atTop (nhds x) →
      f x ≤ liminf (fun n ↦ f (u n)) atTop := by
  intro u x hu
  by_contra hnot
  have hlt : liminf (fun n ↦ f (u n)) atTop < f x := lt_of_not_ge hnot
  obtain ⟨ξ, hξ_left, hξ_right⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  obtain ⟨ns, hns_tendsto, hns_mem⟩ :=
    subseq_mem_lower_level_set_of_liminf_lt f hu hξ_left
  have hx_mem : f x ≤ (ξ : EReal) := by
    exact hLevel ξ hns_mem hns_tendsto
  exact (not_le_of_gt hξ_right) hx_mem

/-- Lemma 1.36: for an extended-real-valued function on a topological space, sequential lower
semicontinuity, sequential closedness of the real-height epigraph, and sequential closedness of
every real lower level set are equivalent. -/
public theorem ereal_seqLowerSemicontinuous_tfae
    (f : X → EReal) :
    List.TFAE [
      ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄, Tendsto u atTop (nhds x) →
        f x ≤ liminf (fun n ↦ f (u n)) atTop,
      IsSeqClosed (realEpigraph f),
      ∀ ξ : ℝ, IsSeqClosed (realSublevelSet f ξ)
    ] := by
  tfae_have 1 → 2 := seq_lower_semicontinuous_implies_real_epigraph_seq_closed f
  tfae_have 2 → 3 := real_epigraph_seq_closed_implies_lower_level_set_seq_closed f
  tfae_have 3 → 1 := lower_level_set_seq_closed_implies_seq_lower_semicontinuous f
  tfae_finish

end

open scoped Topology

/-- For a lower semicontinuous extended-real-valued function avoiding bottom on its
effective domain, its real-valued restriction is lower semicontinuous within that domain. -/
lemma lowerSemicontinuousWithinAt_toReal_effectiveDomain
    {X : Type u} [TopologicalSpace X] {f : X → EReal} (h_closed : LowerSemicontinuous f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) {a : X}
    (ha : a ∈ effective_domain f) :
    LowerSemicontinuousWithinAt (fun x ↦ (f x).toReal) (effective_domain f) a := by
  intro y hy
  have ha_top : f a ≠ ⊤ := (mem_effective_domain.mp ha).ne
  have hya_ereal : (y : EReal) < f a := by
    -- Rewrite `f a` as the real coercion of its finite value at a domain point.
    simpa [EReal.coe_toReal ha_top (h_ne_bot a ha)] using (EReal.coe_lt_coe_iff.mpr hy)
  have hbase :
      ∀ᶠ x in 𝓝[effective_domain f] a, (y : EReal) < f x :=
    h_closed.lowerSemicontinuousWithinAt (effective_domain f) a y hya_ereal
  filter_upwards [self_mem_nhdsWithin, hbase] with x hx hxE
  have hx_top : f x ≠ ⊤ := (mem_effective_domain.mp hx).ne
  -- On the effective domain, `toReal` sits above the original extended-real value.
  have hy_toReal : (y : EReal) < ((f x).toReal : EReal) :=
    lt_of_lt_of_le hxE (EReal.le_coe_toReal hx_top)
  exact EReal.coe_lt_coe_iff.mp hy_toReal

section

open Filter
open scoped Topology

variable {X : Type u} [TopologicalSpace X]

/-- The value of a lower semicontinuous extended-real-valued function at the limit of a
convergent sequence is at most the liminf of its values along that sequence. -/
lemma lowerSemicontinuous_value_le_liminf_along_sequence
    (h : X → EReal) (hclosed : LowerSemicontinuous h) {b : ℕ → X} {bBar : X}
    (hb : Tendsto b atTop (𝓝 bBar)) :
    h bBar ≤ Filter.liminf (fun k ↦ h (b k)) atTop := by
  -- Compare the neighborhood-filter liminf at `bBar` with the mapped sequence filter.
  calc
    h bBar ≤ Filter.liminf h (𝓝 bBar) := hclosed.le_liminf bBar
    _ ≤ Filter.liminf h (Filter.map b atTop) := Filter.liminf_le_liminf_of_le hb
    _ = Filter.liminf (fun k ↦ h (b k)) atTop := by
      rw [← Filter.liminf_comp]
      rfl

/-- On a sequential topological space, an extended-real-valued function is lower semicontinuous
if and only if its value at the limit of each convergent sequence is at most the liminf of its
values along that sequence. -/
theorem lowerSemicontinuous_iff_seq_le_liminf [SequentialSpace X] (f : X → EReal) :
    LowerSemicontinuous f ↔
      ∀ ⦃x : X⦄ ⦃u : ℕ → X⦄,
        Tendsto u atTop (nhds x) → f x ≤ liminf (f ∘ u) atTop := by
  constructor
  · intro hf x u hu
    exact lowerSemicontinuous_value_le_liminf_along_sequence f hf hu
  · refine fun hseq ↦ lowerSemicontinuous_iff_isClosed_preimage.mpr fun a ↦ ?_
    apply IsSeqClosed.isClosed
    intro u x hu_mem hu
    have hliminf_le : liminf (f ∘ u) atTop ≤ a :=
      Filter.liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ hu_mem n)
    exact (hseq hu).trans hliminf_le

end

/-- The pointwise sum of two lower semicontinuous extended-real-valued functions on a
topological space is lower semicontinuous. -/
lemma LowerSemicontinuous.ereal_add {H : Type u} [TopologicalSpace H]
    {g h : H → EReal} (hg : LowerSemicontinuous g)
    (hh : LowerSemicontinuous h) :
    LowerSemicontinuous (fun x ↦ g x + h x) := by
  rw [lowerSemicontinuous_iff_le_liminf]
  intro x
  -- Compare the pointwise sum with the liminf of each summand separately.
  calc
    g x + h x ≤ Filter.liminf g (nhds x) + Filter.liminf h (nhds x) :=
      add_le_add (hg.le_liminf x) (hh.le_liminf x)
    _ ≤ Filter.liminf (fun y ↦ g y + h y) (nhds x) := EReal.le_liminf_add

/-- A finite sum of extended-real-valued lower semicontinuous functions is lower semicontinuous. -/
lemma lowerSemicontinuous_finset_sum_ereal
    {κ α : Type*} [TopologicalSpace α] (a : Finset κ) (f : κ → α → EReal)
    (ha : ∀ i ∈ a, LowerSemicontinuous (f i)) :
    LowerSemicontinuous (fun x : α ↦ Finset.sum a (fun i ↦ f i x)) := by
  classical
  revert ha
  refine Finset.induction_on a ?_ ?_
  · intro _ha
    -- The empty sum is the constant zero function.
    simpa using (lowerSemicontinuous_const : LowerSemicontinuous (fun _ : α ↦ (0 : EReal)))
  · intro i s hi ih hs
    have hi_lsc : LowerSemicontinuous (f i) := hs i (by simp)
    have hs_lsc : LowerSemicontinuous (fun x : α ↦ Finset.sum s (fun j ↦ f j x)) := by
      -- Restrict the family hypothesis to the tail of the finite sum.
      refine ih ?_
      intro j hj
      exact hs j (by simp [hj])
    refine (lowerSemicontinuous_iff_le_liminf).2 ?_
    intro x
    have hi_le : f i x ≤ Filter.liminf (f i) (nhds x) := hi_lsc.le_liminf x
    have hs_le :
        Finset.sum s (fun j ↦ f j x) ≤
          Filter.liminf (fun y ↦ Finset.sum s (fun j ↦ f j y)) (nhds x) := hs_lsc.le_liminf x
    -- Rewrite the inserted sum as a head-plus-tail decomposition, then combine the liminf bounds.
    calc
      Finset.sum (insert i s) (fun j ↦ f j x) = f i x + Finset.sum s (fun j ↦ f j x) := by
        simp [Finset.sum_insert, hi]
      _ ≤
          Filter.liminf (f i) (nhds x) +
            Filter.liminf (fun y ↦ Finset.sum s (fun j ↦ f j y)) (nhds x) :=
        add_le_add hi_le hs_le

      _ ≤ Filter.liminf (fun y ↦ f i y + Finset.sum s (fun j ↦ f j y)) (nhds x) :=
        EReal.le_liminf_add
      _ = Filter.liminf (fun y ↦ Finset.sum (insert i s) (fun j ↦ f j y)) (nhds x) := by
        simp [hi]

private lemma lowerSemicontinuous_const_mul_of_pos {X : Type u} [TopologicalSpace X]
    {a : ℝ} (ha : 0 < a) {g : X → EReal}
    (hg : LowerSemicontinuous g) :
    LowerSemicontinuous (fun x ↦ (a : EReal) * g x) := by
  rw [lowerSemicontinuous_iff_le_liminf]
  intro x
  have ha_nonneg : (0 : EReal) ≤ (a : EReal) := by
    exact_mod_cast (le_of_lt ha : 0 ≤ a)
  calc
    (a : EReal) * g x ≤ (a : EReal) * Filter.liminf g (nhds x) :=
      (monotone_mul_left_of_nonneg ha_nonneg) (hg.le_liminf x)
    _ = Filter.liminf (fun y ↦ (a : EReal) * g y) (nhds x) := by
      symm
      exact EReal.liminf_const_mul_of_nonneg_of_ne_top ha_nonneg (EReal.coe_ne_top a)

/-- A finite positive weighted sum of lower semicontinuous extended-real-valued
functions is lower semicontinuous.

This holds on every topological space and for any finite index type. -/
public theorem lowerSemicontinuous_weighted_sum
    {X : Type u} [TopologicalSpace X] {ι : Type v} [Finite ι]
    {f : ι → X → EReal} {α : ι → ℝ}
    (hα : ∀ i, 0 < α i) (hf : ∀ i, LowerSemicontinuous (f i)) :
    let _ : Fintype ι := Fintype.ofFinite ι
    LowerSemicontinuous (fun x ↦ ∑ i, ((α i : EReal) * f i x)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hweighted :
      ∀ i ∈ (Finset.univ : Finset ι), LowerSemicontinuous (fun x ↦ (α i : EReal) * f i x) :=
    fun i _ ↦ lowerSemicontinuous_const_mul_of_pos (hα i) (hf i)
  simpa using lowerSemicontinuous_finset_sum_ereal (Finset.univ : Finset ι)
    (fun i x ↦ (α i : EReal) * f i x) hweighted


section

variable {X : Type u} [TopologicalSpace X]

/-- The intersection of a closed set with a real EReal sublevel set is closed for a lower
semicontinuous extended-real-valued function. -/
theorem isClosed_inter_real_sublevelSet
    (f : X → EReal) (C : Set X) (fOpt : ℝ)
    (hC_closed : IsClosed C) (hf_closed : LowerSemicontinuous f) :
    IsClosed (C ∩ f ⁻¹' Set.Iic (fOpt : EReal)) := by
  have hsublevel_closed : IsClosed (f ⁻¹' Set.Iic (fOpt : EReal)) :=
    (lowerSemicontinuous_iff_isClosed_real_sublevelSets f).mp hf_closed fOpt
  exact hC_closed.inter hsublevel_closed

end

section

variable {X : Type u} [PseudoMetricSpace X]

/-- A point outside a nonempty closed real sublevel intersection has strictly positive infimum
metric distance from that intersection. -/
theorem infDist_pos_of_not_mem_inter_real_sublevelSet
    (f : X → EReal) (C : Set X) (fOpt : ℝ)
    (hC_closed : IsClosed C) (hf_closed : LowerSemicontinuous f)
    (hX_nonempty : (C ∩ f ⁻¹' Set.Iic (fOpt : EReal)).Nonempty)
    {x : X} (hx : x ∉ C ∩ f ⁻¹' Set.Iic (fOpt : EReal)) :
    0 < Metric.infDist x (C ∩ f ⁻¹' Set.Iic (fOpt : EReal)) := by
  have hX_closed : IsClosed (C ∩ f ⁻¹' Set.Iic (fOpt : EReal)) :=
    isClosed_inter_real_sublevelSet f C fOpt hC_closed hf_closed
  exact (hX_closed.notMem_iff_infDist_pos hX_nonempty).mp hx

end

/-- A lower semicontinuous extended-real-valued function has the same supremum on a set
and on its closure. -/
public theorem ERealFunction.sSup_image_closure_eq_of_lowerSemicontinuous
    {H : Type u} [TopologicalSpace H] {f : H → EReal}
    (hf : LowerSemicontinuous f) (C : Set H) :
    sSup (f '' closure C) = sSup (f '' C) := by
  refine le_antisymm (sSup_le ?_) (sSup_le_sSup (Set.image_mono subset_closure))
  have hsubset : C ⊆ f ⁻¹' Set.Iic (sSup (f '' C)) :=
    fun x hx ↦ le_sSup (Set.mem_image_of_mem f hx)
  rintro _ ⟨x, hx, rfl⟩
  exact closure_minimal hsubset (hf.isClosed_preimage _) hx


section

open scoped Topology

variable {X : Type*} [TopologicalSpace X]

/-- Closedness of all real sublevels implies closedness of the bottom sublevel. -/
public lemma isClosed_sublevel_bot_of_closed_sublevels {f : X → EReal}
    (h : ∀ α : ℝ, IsClosed {x | f x ≤ (α : EReal)}) :
    IsClosed {x | f x ≤ (⊥ : EReal)} :=
  isClosed_erealSublevelSet_of_isClosed_realSublevelSets h ⊥

/-- A lower semicontinuous minorant lies below the neighborhood liminf of its majorant. -/
public lemma lowerSemicontinuous_le_liminf_of_le
    {f g : X → EReal}
    (hg : LowerSemicontinuous g) (hle : g ≤ f) :
    ∀ x, g x ≤ Filter.liminf (fun y : X => f y) (𝓝 x) := by
  intro x
  have hle_liminf_g :
      g x ≤ Filter.liminf (fun y : X => g y) (𝓝 x) := by
    simpa using (hg.le_liminf x)
  have h_eventually :
      ∀ᶠ y in 𝓝 x, g y ≤ f y :=
    Filter.Eventually.of_forall (fun y => hle y)
  have hle_liminf :
      Filter.liminf (fun y : X => g y) (𝓝 x) ≤
        Filter.liminf (fun y : X => f y) (𝓝 x) :=
    Filter.liminf_le_liminf h_eventually
  exact le_trans hle_liminf_g hle_liminf

/-- A real bound on the neighborhood liminf puts the point in the closure of every
real sublevel set whose threshold is strictly higher. -/
public lemma liminf_le_mem_iInter_closure_sublevel
    {f : X → EReal} {α : Real} {x : X} :
    Filter.liminf (fun y : X => f y) (𝓝 x) ≤ (α : EReal) →
      x ∈ ⋂ (μ : {μ : Real // μ > α}),
        closure {y | f y ≤ ((μ : Real) : EReal)} := by
  intro hlim
  simp
  intro μ hμ
  have hlt : (α : EReal) < ((μ : Real) : EReal) := by
    exact (EReal.coe_lt_coe_iff).2 hμ
  have hfreq :
      ∃ᶠ y in 𝓝 x, f y < ((μ : Real) : EReal) := by
    have hlim' :=
      (Filter.liminf_le_iff (f := 𝓝 x) (u := fun y : X => f y)
        (x := (α : EReal))).1 hlim
    exact hlim' _ hlt
  have hfreq_le :
      ∃ᶠ y in 𝓝 x, f y ≤ ((μ : Real) : EReal) :=
    hfreq.mono (fun y hy => le_of_lt hy)
  refine (mem_closure_iff_frequently).2 ?_
  simpa using hfreq_le

/-- Membership in the closures of all real sublevel sets strictly above a threshold
bounds the neighborhood liminf by that threshold. -/
public lemma liminf_le_of_mem_iInter_closure_sublevel
    {f : X → EReal} {α : Real} {x : X} :
    x ∈ ⋂ (μ : {μ : Real // μ > α}),
        closure {y | f y ≤ ((μ : Real) : EReal)} →
      Filter.liminf (fun y : X => f y) (𝓝 x) ≤ (α : EReal) := by
  classical
  intro hx
  by_contra hgt
  have hlt : (α : EReal) < Filter.liminf (fun y : X => f y) (𝓝 x) :=
    lt_of_not_ge hgt
  obtain ⟨μ, hαμ, hμlt⟩ := EReal.exists_between_coe_real hlt
  have hμ : μ > α := (EReal.coe_lt_coe_iff).1 hαμ
  have hxμ :
      x ∈ closure {y | f y ≤ ((μ : Real) : EReal)} := by
    have hx' :
        ∀ μ : {μ : Real // μ > α},
          x ∈ closure {y | f y ≤ ((μ : Real) : EReal)} := by
      simpa using hx
    exact hx' ⟨μ, hμ⟩
  have hfreq :
      ∃ᶠ y in 𝓝 x, f y ≤ ((μ : Real) : EReal) := by
    have := (mem_closure_iff_frequently).1 hxμ
    simpa using this
  have hlim :
      Filter.liminf (fun y : X => f y) (𝓝 x) ≤ ((μ : Real) : EReal) :=
    Filter.liminf_le_of_frequently_le' hfreq
  exact (not_lt_of_ge hlim) hμlt

/-- The real `α`-sublevel set of the neighborhood liminf is the intersection of the
closures of the weak sublevel sets at all real thresholds strictly above `α`. -/
public lemma sublevel_liminf_eq_iInter_closure_sublevel (f : X → EReal) (α : ℝ) :
    {x | Filter.liminf f (𝓝 x) ≤ (α : EReal)} =
      ⋂ (μ : {μ : ℝ // μ > α}), closure {x | f x ≤ ((μ : ℝ) : EReal)} := by
  ext x
  exact ⟨liminf_le_mem_iInter_closure_sublevel, liminf_le_of_mem_iInter_closure_sublevel⟩

/-- If `f` equals its global lower bound `c` on a set `s`, then its neighborhood liminf
equals `c` at every point of the closure of `s`. -/
public lemma ERealFunction.liminf_eq_const_of_mem_closure (f : X → EReal)
    {s : Set X} {c : EReal} (heq : ∀ y ∈ s, f y = c) (hle : ∀ y, c ≤ f y)
    {x : X} (hx : x ∈ closure s) : Filter.liminf f (𝓝 x) = c := by
  apply le_antisymm
  · exact Filter.liminf_le_of_frequently_le'
      ((mem_closure_iff_frequently.mp hx).mono fun y hy ↦ (heq y hy).le)
  · exact Filter.le_liminf_of_le (h := Filter.Eventually.of_forall hle)

/-- If `f` is constant with value `c` off the closure of `s`, its neighborhood liminf
equals `c` at each point outside that closure. -/
public lemma ERealFunction.liminf_eq_const_outside_closure (f : X → EReal)
    {s : Set X} {c : EReal} (heq : ∀ y ∉ closure s, f y = c)
    {x : X} (hx : x ∉ closure s) : Filter.liminf f (𝓝 x) = c := by
  have houtside : ∀ᶠ y in 𝓝 x, y ∉ closure s :=
    isClosed_closure.isOpen_compl.mem_nhds hx
  calc
    Filter.liminf f (𝓝 x) = Filter.liminf (fun _ : X ↦ c) (𝓝 x) :=
      Filter.liminf_congr (houtside.mono heq)
    _ = c := Filter.liminf_const c

end

open Filter

/-- If `y` is outside the closure of the strict `ε`-sublevel, the point `(y, r)` is outside
the closure of the real epigraph at every real height `r < ε`. -/
theorem not_mem_closure_realEpigraph_of_not_mem_closure_strictSublevel
    {F : Type*} [TopologicalSpace F] {k : F → EReal} {y : F} {r ε : ℝ} (hr : r < ε)
    (hy : y ∉ closure {z : F | k z < (ε : EReal)}) :
    (y, r) ∉ closure (realEpigraph k) := by
  classical
  -- Work with `U = (closure A)ᶜ` where `A = {k < ε}`.
  let A : Set F := {z : F | k z < (ε : EReal)}
  let U : Set F := (closure A)ᶜ
  have hyU : y ∈ U := by simpa [U] using hy
  have hU_nhds : U ∈ 𝓝 y := by
    have hU_open : IsOpen U := by
      simp [U]
    exact hU_open.mem_nhds hyU
  have hI_nhds : Set.Iio ε ∈ 𝓝 r := Iio_mem_nhds hr
  have hprod_nhds : U ×ˢ Set.Iio ε ∈ 𝓝 (y, r) := by
    refine (mem_nhds_prod_iff).2 ?_
    exact ⟨U, hU_nhds, Set.Iio ε, hI_nhds, by intro p hp; exact hp⟩

  intro hmem
  rcases (mem_closure_iff_nhds).1 hmem (U ×ˢ Set.Iio ε) hprod_nhds with ⟨p, hp⟩
  have hpU : p.1 ∈ U := hp.1.1
  have hpI : p.2 < ε := hp.1.2
  have hpEpi : k p.1 ≤ (p.2 : EReal) := hp.2
  have hpA : p.1 ∈ A := by
    have hpI' : (p.2 : EReal) < (ε : EReal) := by
      simpa using (EReal.coe_lt_coe_iff.2 hpI)
    exact lt_of_le_of_lt hpEpi hpI'
  have hpcl : p.1 ∈ closure A := subset_closure hpA
  exact hpU (by simpa [U] using hpcl)

/-- The closure of a real epigraph is upward closed in the real height coordinate. -/
theorem mem_closure_realEpigraph_of_le
    {F : Type*} [TopologicalSpace F] {k : F → EReal} {x : F} {r r' : ℝ}
    (hr : (x, r) ∈ closure (realEpigraph k)) (hrr' : r ≤ r') :
    (x, r') ∈ closure (realEpigraph k) := by
  classical
  set epi : Set (F × ℝ) := realEpigraph k
  have hshift : ∀ {s : ℝ}, 0 ≤ s → (fun p : F × ℝ => (p.1, p.2 + s)) '' epi ⊆ epi := by
    intro s hs
    rintro _ ⟨p, hp, rfl⟩
    have hp' : k p.1 ≤ (p.2 : EReal) := hp
    have hsE : (0 : EReal) ≤ (s : EReal) := by simpa [EReal.coe_nonneg] using hs
    have : k p.1 ≤ (p.2 : EReal) + (s : EReal) := hp'.trans (le_add_of_nonneg_right hsE)
    simpa [epi, realEpigraph, EReal.coe_add, add_assoc] using this
  have hcont : Continuous fun p : F × ℝ => (p.1, p.2 + (r' - r)) := by
    refine continuous_fst.prodMk ?_
    exact continuous_snd.add continuous_const
  have hmem :
      (x, r') ∈ (fun p : F × ℝ => (p.1, p.2 + (r' - r))) '' closure epi := by
    refine ⟨(x, r), hr, ?_⟩
    ext <;> simp [sub_eq_add_neg]
  have :
      (fun p : F × ℝ => (p.1, p.2 + (r' - r))) '' closure epi ⊆ closure epi := by
    have himg :
        (fun p : F × ℝ => (p.1, p.2 + (r' - r))) '' closure epi ⊆
          closure ((fun p : F × ℝ => (p.1, p.2 + (r' - r))) '' epi) :=
      image_closure_subset_closure_image hcont
    refine himg.trans ?_
    have hsub :
        (fun p : F × ℝ => (p.1, p.2 + (r' - r))) '' epi ⊆ epi := by
      exact hshift (sub_nonneg.mpr hrr')
    exact closure_mono hsub
  simpa [epi] using this hmem

/-- A continuous real-valued function, coerced to `EReal` and diminished by a fixed
extended-real value, is lower semicontinuous. -/
theorem Continuous.lowerSemicontinuous_coe_ereal_sub_const {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} (hf : Continuous f) (c : EReal) :
    LowerSemicontinuous (fun x => (f x : EReal) - c) := by
  have hcoe : Continuous (fun x => (f x : EReal)) := continuous_coe_real_ereal.comp hf
  have hpair : Continuous (fun x => ((f x : EReal), -c)) :=
    hcoe.prodMk continuous_const
  simpa only [Function.comp_def, sub_eq_add_neg] using
    EReal.lowerSemicontinuous_add.comp hpair

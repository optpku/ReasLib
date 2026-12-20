/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Qiming Dai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.EpigraphHull
public import ReasLib.Analysis.Convex.FunctionClosure
public import ReasLib.Analysis.Convex.Homogenization.Sum
import ReasLib.Analysis.Convex.RecessionCone.Topology
import ReasLib.Analysis.Convex.RecessionFunction.Epigraph
import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.Blocks
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Convex hulls of functions with common recession

For a nonempty finite family of closed proper convex functions with the same recession
function, their convex hull function is closed and proper and has that same recession
function. Its epigraph is the convex hull of the union of the individual epigraphs.
A convex combination of family values attains the hull formula, with the chosen base
points averaging to the prescribed argument.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 9.
-/

public section

open scoped Pointwise BigOperators Topology

/-- Closed proper convex functions have closed, convex, nonempty epigraphs. -/
lemma epigraph_family_closed_convex_nonempty {n m : Nat}
    {f : Fin m → (Fin n → Real) → EReal}
    (hclosed : ∀ i, ERealFunction.ClosedConvexFunction (f i))
    (hproper : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (f i)) :
    ∀ i,
      Set.Nonempty (epigraph (Set.univ : Set (Fin n → Real)) (f i)) ∧
        IsClosed (epigraph (Set.univ : Set (Fin n → Real)) (f i)) ∧
        Convex ℝ (epigraph (Set.univ : Set (Fin n → Real)) (f i)) := by
  intro i
  exact ⟨(hproper i).2.1, isClosed_epigraph_univ_of_lowerSemicontinuous (hclosed i).2,
    convex_epigraph_of_convexFunctionOn (hproper i).1⟩

/-- If the unrestricted supremum of the increments of each proper convex function is
the same function, the recession cone of each real-height epigraph is the epigraph of
that common function. -/
lemma rayRecessionCone_epigraph_eq_epigraph_k {n m : Nat}
    {f : Fin m → (Fin n → Real) → EReal} {k : (Fin n → Real) → EReal}
    (hconv : ∀ i, Convex ℝ (epigraph (Set.univ : Set (Fin n → Real)) (f i)))
    (hproper : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (f i))
    (hk :
      ∀ (i : Fin m) (y : Fin n → Real),
        k y = sSup { r : EReal | ∃ x : Fin n → Real, r = f i (x + y) - f i x }) :
    ∀ i,
      Set.rayRecessionCone ℝ (epigraph (Set.univ : Set (Fin n → Real)) (f i)) =
        epigraph (Set.univ : Set (Fin n → Real)) k := by
  intro i
  let g : (Fin n → ℝ) → Set.Ioi (⊥ : EReal) :=
    fun x => ⟨f i x, properConvexFunctionOn_univ_imp_bot_lt (hproper i) x⟩
  rw [Set.rayRecessionCone_eq_add_mem (hconv i), epigraph_univ_eq_realEpigraph (f := f i)]
  ext p
  obtain ⟨y, a⟩ := p
  have htranslate :
      (∀ q ∈ realEpigraph (f i), q + (y, a) ∈ realEpigraph (f i)) ↔
        (y, a) ∈ Set.translationRecessionCone (realEpigraph (f i)) := by
    rw [Set.mem_translationRecessionCone_iff]
    constructor
    · intro h q hq
      rcases Set.mem_add.mp hq with ⟨d, hd, z, hz, rfl⟩
      rw [Set.mem_singleton_iff.mp hd, add_comm]
      exact h z hz
    · intro h q hq
      rw [add_comm]
      exact h (Set.mem_add.mpr ⟨(y, a), Set.mem_singleton _, q, hq, rfl⟩)
  have hincrements :
      (y, a) ∈ Set.translationRecessionCone (realEpigraph (f i)) ↔
        ∀ x ∈ ERealFunction.effectiveDomain g, f i (x + y) - f i x ≤ (a : EReal) :=
    ERealFunction.mem_translationRecessionCone_realEpigraph_iff (f := g)
  change (∀ q ∈ realEpigraph (f i),
    q + (y, a) ∈ realEpigraph (f i)) ↔ _
  rw [htranslate, hincrements, mem_epigraph_univ_iff, hk i y]
  constructor
  · intro h
    apply sSup_le
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ ERealFunction.effectiveDomain g
    · exact h x hx
    · have htop : f i x = ⊤ :=
        top_unique (le_of_not_gt (fun hlt => hx (ERealFunction.mem_effectiveDomain_iff.mpr hlt)))
      rw [htop, EReal.sub_top]
      exact bot_le
  · intro h x _
    have hmem : f i (x + y) - f i x ∈
        {r : EReal | ∃ z : Fin n → ℝ, r = f i (z + y) - f i z} := ⟨x, rfl⟩
    exact (le_sSup hmem).trans h

/-- For a nonempty finite family of closed proper convex functions with the same
increment supremum `k`, the convex hull of the union of their real-height epigraphs is
closed in the coordinate product, and its recession cone is the epigraph of `k`. -/
lemma convexHull_union_epigraph_closed_recession_prod {n m : Nat}
    {f : Fin m → (Fin n → Real) → EReal} {k : (Fin n → Real) → EReal}
    (hclosed : ∀ i, ERealFunction.ClosedConvexFunction (f i))
    (hproper : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (f i))
    (hk :
      ∀ (i : Fin m) (y : Fin n → Real),
        k y = sSup { r : EReal | ∃ x : Fin n → Real, r = f i (x + y) - f i x })
    (hm : 0 < m) :
    let C0 : Set ((Fin n → Real) × Real) :=
      convexHull ℝ (⋃ i, epigraph (Set.univ : Set (Fin n → Real)) (f i))
    IsClosed C0 ∧
      Set.rayRecessionCone ℝ C0 = epigraph (Set.univ : Set (Fin n → Real)) k := by
  classical
  intro C0
  let e := prodLinearEquiv_append (n := n)
  let hhome := e.toAffineEquiv.toContinuousAffineEquiv.toHomeomorph
  have hhome_eq : (hhome : _ → _) = (e : _ → _) := rfl
  let C' : Fin m → Set (EuclideanSpace Real (Fin (n + 1))) :=
    fun i => e '' epigraph (Set.univ : Set (Fin n → Real)) (f i)
  have hC : ∀ i,
      Set.Nonempty (epigraph (Set.univ : Set (Fin n → Real)) (f i)) ∧
        IsClosed (epigraph (Set.univ : Set (Fin n → Real)) (f i)) ∧
        Convex ℝ (epigraph (Set.univ : Set (Fin n → Real)) (f i)) :=
    epigraph_family_closed_convex_nonempty (hclosed := hclosed) (hproper := hproper)
  have hCne : ∀ i, Set.Nonempty (C' i) := by
    intro i
    rcases (hC i).1 with ⟨p, hp⟩
    exact ⟨e p, ⟨p, hp, rfl⟩⟩
  have hCclosed : ∀ i, IsClosed (C' i) := by
    intro i
    have hclosed_epi :
        IsClosed (epigraph (Set.univ : Set (Fin n → Real)) (f i)) := (hC i).2.1
    have hclosed' :
        IsClosed ((hhome : _ → _) '' epigraph (Set.univ : Set (Fin n → Real)) (f i)) :=
      (hhome.isClosed_image (s := epigraph (Set.univ : Set (Fin n → Real)) (f i))).2 hclosed_epi
    simpa only [C', hhome_eq] using hclosed'
  have hCconv : ∀ i, Convex ℝ (C' i) := by
    intro i
    have hconv_epi :
        Convex ℝ (epigraph (Set.univ : Set (Fin n → Real)) (f i)) := (hC i).2.2
    simpa [C'] using hconv_epi.linear_image e.toLinearMap
  have hK : ∀ i, Set.rayRecessionCone ℝ (C' i) =
      e '' epigraph (Set.univ : Set (Fin n → Real)) k := by
    intro i
    have hrec_i :
        Set.rayRecessionCone ℝ (epigraph (Set.univ : Set (Fin n → Real)) (f i)) =
          epigraph (Set.univ : Set (Fin n → Real)) k :=
      (rayRecessionCone_epigraph_eq_epigraph_k (f := f) (k := k)
        (hconv := fun j => (hC j).2.2) (hproper := hproper) hk) i
    calc
      Set.rayRecessionCone ℝ (C' i) =
          e '' Set.rayRecessionCone ℝ (epigraph (Set.univ : Set (Fin n → Real)) (f i)) := by
            simpa [C'] using
              (Set.rayRecessionCone_image_linearEquiv (e := e)
                (C := epigraph (Set.univ : Set (Fin n → Real)) (f i)))
      _ = e '' epigraph (Set.univ : Set (Fin n → Real)) k := by
            simp [hrec_i]
  have hC0' :
      IsClosed (convexHull ℝ (⋃ i, C' i)) ∧
        Set.rayRecessionCone ℝ (convexHull ℝ (⋃ i, C' i)) =
          e '' epigraph (Set.univ : Set (Fin n → Real)) k := by
    simpa using
      (EuclideanSpace.convexHull_iUnion_closed_of_common_recessionCone (C := C')
        (K := e '' epigraph (Set.univ : Set (Fin n → Real)) k)
        hCne hCclosed hCconv hK hm)
  have hC0_image :
      e '' C0 = convexHull ℝ (⋃ i, C' i) := by
    have himage :
        e '' (⋃ i, epigraph (Set.univ : Set (Fin n → Real)) (f i)) =
          ⋃ i, e '' epigraph (Set.univ : Set (Fin n → Real)) (f i) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rcases Set.mem_iUnion.1 hx with ⟨i, hx⟩
        exact Set.mem_iUnion.2 ⟨i, ⟨x, hx, rfl⟩⟩
      · intro hy
        rcases Set.mem_iUnion.1 hy with ⟨i, hy⟩
        rcases hy with ⟨x, hx, rfl⟩
        exact ⟨x, Set.mem_iUnion.2 ⟨i, hx⟩, rfl⟩
    calc
      e '' C0 =
          convexHull ℝ
            (e '' (⋃ i, epigraph (Set.univ : Set (Fin n → Real)) (f i))) := by
              simpa [C0] using
                (LinearMap.image_convexHull (f := e.toLinearMap)
                  (s := ⋃ i, epigraph (Set.univ : Set (Fin n → Real)) (f i)))
      _ =
          convexHull ℝ
            (⋃ i, e '' epigraph (Set.univ : Set (Fin n → Real)) (f i)) := by
            simp [himage]
      _ = convexHull ℝ (⋃ i, C' i) := by rfl
  have hclosed_image : IsClosed (e '' C0) := by
    simpa [hC0_image] using hC0'.1
  have hclosed : IsClosed C0 := by
    have hclosed' : IsClosed ((hhome : _ → _) '' C0) := by
      simpa only [hhome_eq] using hclosed_image
    exact (hhome.isClosed_image (s := C0)).1 hclosed'
  have hrec_image :
      Set.rayRecessionCone ℝ (e '' C0) =
        e '' epigraph (Set.univ : Set (Fin n → Real)) k := by
    simpa [hC0_image] using hC0'.2
  have hrec_image' :
      e '' Set.rayRecessionCone ℝ C0 =
        e '' epigraph (Set.univ : Set (Fin n → Real)) k := by
    simpa [Set.rayRecessionCone_image_linearEquiv (e := e) (C := C0)] using hrec_image
  have hrec : Set.rayRecessionCone ℝ C0 = epigraph (Set.univ : Set (Fin n → Real)) k := by
    ext v
    constructor
    · intro hv
      have hv' : e v ∈ e '' epigraph (Set.univ : Set (Fin n → Real)) k := by
        have hv'' : e v ∈ e '' Set.rayRecessionCone ℝ C0 := ⟨v, hv, rfl⟩
        simpa [hrec_image'] using hv''
      rcases hv' with ⟨w, hw, hw_eq⟩
      have hw' : w = v := by
        apply e.injective
        simp [hw_eq]
      simpa [hw'] using hw
    · intro hv
      have hv' : e v ∈ e '' Set.rayRecessionCone ℝ C0 := by
        have hv'' : e v ∈ e '' epigraph (Set.univ : Set (Fin n → Real)) k := ⟨v, hv, rfl⟩
        simpa [hrec_image'] using hv''
      rcases hv' with ⟨w, hw, hw_eq⟩
      have hw' : w = v := by
        apply e.injective
        simp [hw_eq]
      simpa [hw'] using hw
  exact ⟨hclosed, hrec⟩

namespace ReasLib.Analysis.Convex

/-- For a nonempty finite family of proper convex functions, a common function given by the
unrestricted supremum of increments vanishes at the origin. -/
lemma commonRecession_zero {n m : Nat}
    {f : Fin m → (Fin n → Real) → EReal} {k : (Fin n → Real) → EReal}
    (hproper : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (f i))
    (hk :
      ∀ (i : Fin m) (y : Fin n → Real),
        k y = sSup { r : EReal | ∃ x : Fin n → Real, r = f i (x + y) - f i x })
    (hm : 0 < m) :
    k 0 = (0 : EReal) := by
  classical
  let i0 : Fin m := ⟨0, hm⟩
  rcases exists_point_ne_top_of_proper (hproper i0) with ⟨x0, hx0_top⟩
  have hx0_bot : f i0 x0 ≠ (⊥ : EReal) := (hproper i0).2.2 x0 (by simp)
  have hmem0 :
      (0 : EReal) ∈
        { r : EReal | ∃ x : Fin n → Real, r = f i0 (x + 0) - f i0 x } := by
    refine ⟨x0, ?_⟩
    have hsub' : f i0 x0 - f i0 x0 = 0 := EReal.sub_self hx0_top hx0_bot
    simpa using hsub'.symm
  have hsup_le :
      sSup { r : EReal | ∃ x : Fin n → Real, r = f i0 (x + 0) - f i0 x } ≤ (0 : EReal) := by
    refine sSup_le ?_
    intro r hr
    rcases hr with ⟨x, rfl⟩
    simpa using (EReal.sub_self_le_zero (x := f i0 x))
  have hsup_ge :
      (0 : EReal) ≤
        sSup { r : EReal | ∃ x : Fin n → Real, r = f i0 (x + 0) - f i0 x } :=
    le_sSup hmem0
  have hsup_eq :
      sSup { r : EReal | ∃ x : Fin n → Real, r = f i0 (x + 0) - f i0 x } = (0 : EReal) :=
    le_antisymm hsup_le hsup_ge
  simpa [hk i0 0] using hsup_eq

/-- For a nonempty finite family of closed proper convex functions with the same recession
function, the upward unit vector is a recession direction of the convex hull of the
union of their epigraphs. -/
lemma zero_one_mem_rayRecessionCone_convexHull_union_epigraph {n m : Nat}
    {f : Fin m → (Fin n → Real) → EReal} {k : (Fin n → Real) → EReal}
    (hclosed : ∀ i, ERealFunction.ClosedConvexFunction (f i))
    (hproper : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (f i))
    (hk :
      ∀ (i : Fin m) (y : Fin n → Real),
        k y = sSup { r : EReal | ∃ x : Fin n → Real, r = f i (x + y) - f i x })
    (hm : 0 < m) :
    let C0 : Set ((Fin n → Real) × Real) :=
      convexHull ℝ (⋃ i, epigraph (Set.univ : Set (Fin n → Real)) (f i))
    (0, (1 : Real)) ∈ Set.rayRecessionCone ℝ C0 := by
  classical
  intro C0
  have hC0 :
      IsClosed C0 ∧
        Set.rayRecessionCone ℝ C0 = epigraph (Set.univ : Set (Fin n → Real)) k := by
    simpa only [C0] using
      (convexHull_union_epigraph_closed_recession_prod (f := f) (k := k)
        (hclosed := hclosed) (hproper := hproper) hk hm)
  have hk0 : k 0 = (0 : EReal) := commonRecession_zero (hproper := hproper) (hk := hk) hm
  have hmem : (0, (1 : Real)) ∈ epigraph (Set.univ : Set (Fin n → Real)) k := by
    apply (mem_epigraph_univ_iff (f := k)).2
    have hle : (0 : EReal) ≤ (1 : EReal) := by
      exact (EReal.coe_le_coe_iff).2 (by norm_num)
    simp [hk0]
  simpa [hC0.2] using hmem

/-- If the convex hull of the union of the epigraphs is closed, has the upward unit vector
as a recession direction, and is contained in the epigraph of the hull function, then
it equals the epigraph of the hull function. -/
lemma epigraph_convexHullFunctionFamily_eq_convexHull {n m : Nat}
    {f : Fin m → (Fin n → Real) → EReal}
    (hsubset :
      convexHull ℝ (⋃ i, epigraph (Set.univ : Set (Fin n → Real)) (f i)) ⊆
        epigraph (Set.univ : Set (Fin n → Real)) (convexHullFunctionFamily f))
    (hclosed :
      IsClosed (convexHull ℝ (⋃ i, epigraph (Set.univ : Set (Fin n → Real)) (f i))))
    (hrec :
      (0, (1 : Real)) ∈
        Set.rayRecessionCone ℝ
          (convexHull ℝ (⋃ i, epigraph (Set.univ : Set (Fin n → Real)) (f i)))) :
    epigraph (Set.univ : Set (Fin n → Real)) (convexHullFunctionFamily f) =
      convexHull ℝ (⋃ i, epigraph (Set.univ : Set (Fin n → Real)) (f i)) := by
  classical
  apply Set.Subset.antisymm
  · intro p hp
    rcases p with ⟨x, μ⟩
    let C0 : Set ((Fin n → Real) × Real) :=
      convexHull ℝ (⋃ i, epigraph (Set.univ : Set (Fin n → Real)) (f i))
    have hle :
        convexHullFunctionFamily f x ≤ (μ : EReal) :=
      (mem_epigraph_univ_iff (f := convexHullFunctionFamily f)).1 hp
    let Sx : Set ℝ := { μ : ℝ | (x, μ) ∈ C0 }
    have hEq :
        convexHullFunctionFamily f x =
          sInf ((fun μ : ℝ => (μ : EReal)) '' Sx) := by
      have hEq' :=
        congrArg (fun g => g x) (convexHullFunctionFamily_eq_inf_section_ereal (f := f))
      simpa [Sx, C0] using hEq'
    have hseq :
        ∀ k : ℕ, (x, μ + 1 / ((k : ℝ) + 1)) ∈ C0 := by
      intro k
      have hpos : 0 < (1 / ((k : ℝ) + 1)) := by
        have hden : 0 < (k : ℝ) + 1 := by nlinarith
        exact one_div_pos.2 hden
      have hμlt_real : μ < μ + 1 / ((k : ℝ) + 1) := by linarith
      have hμlt :
          (μ : EReal) < (μ + 1 / ((k : ℝ) + 1) : ℝ) :=
        (EReal.coe_lt_coe_iff).2 hμlt_real
      have hlt :
          convexHullFunctionFamily f x < (μ + 1 / ((k : ℝ) + 1) : ℝ) :=
        lt_of_le_of_lt hle hμlt
      have hlt' :
          sInf ((fun μ : ℝ => (μ : EReal)) '' Sx) <
            (μ + 1 / ((k : ℝ) + 1) : ℝ) := by
        simpa [hEq] using hlt
      rcases (sInf_lt_iff).1 hlt' with ⟨z, hz, hzlt⟩
      rcases hz with ⟨μ', hμ', rfl⟩
      have hμ'lt : μ' < μ + 1 / ((k : ℝ) + 1) :=
        (EReal.coe_lt_coe_iff).1 hzlt
      have hdiff_nonneg : 0 ≤ μ + 1 / ((k : ℝ) + 1) - μ' := by linarith
      have hmem' :
          (x, μ') + (μ + 1 / ((k : ℝ) + 1) - μ') • (0, (1 : Real)) ∈ C0 :=
        (Set.mem_rayRecessionCone_iff.mp hrec) hμ'
          (μ + 1 / ((k : ℝ) + 1) - μ') hdiff_nonneg
      simpa [C0, smul_eq_mul, sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
        mul_comm, mul_left_comm, mul_assoc] using hmem'
    have htend :
        Filter.Tendsto (fun k : ℕ => (x, μ + 1 / ((k : ℝ) + 1))) Filter.atTop
          (𝓝 (x, μ)) := by
      refine (Prod.tendsto_iff
        (seq := fun k : ℕ => (x, μ + 1 / ((k : ℝ) + 1)))
        (p := (x, μ))).2 ?_
      constructor
      · exact
          (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => x) Filter.atTop (𝓝 x))
      · have hconst :
            Filter.Tendsto (fun _ : ℕ => μ) Filter.atTop (𝓝 μ) := tendsto_const_nhds
        have hdiv :
            Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1))
              Filter.atTop (𝓝 (0 : ℝ)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have hsum := hconst.add hdiv
        simpa [add_zero] using hsum
    have hmem :
        ∀ᶠ k : ℕ in Filter.atTop,
          (x, μ + 1 / ((k : ℝ) + 1)) ∈ C0 :=
      Filter.Eventually.of_forall hseq
    exact hclosed.mem_of_tendsto htend hmem
  · exact hsubset

/-- The convex hull function of a nonempty finite family of closed proper convex functions
with the same recession function never takes the value `⊥`. -/
lemma convexHullFunctionFamily_ne_bot {n m : Nat}
    {f : Fin m → (Fin n → Real) → EReal} {k : (Fin n → Real) → EReal}
    (hclosed : ∀ i, ERealFunction.ClosedConvexFunction (f i))
    (hproper : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (f i))
    (hk :
      ∀ (i : Fin m) (y : Fin n → Real),
        k y = sSup { r : EReal | ∃ x : Fin n → Real, r = f i (x + y) - f i x })
    (hm : 0 < m) :
    let fconv : (Fin n → Real) → EReal := convexHullFunctionFamily f
    ∀ x : Fin n → Real, fconv x ≠ (⊥ : EReal) := by
  classical
  intro fconv x
  by_contra hbot
  let C0 : Set ((Fin n → Real) × Real) :=
    convexHull ℝ (⋃ i, epigraph (Set.univ : Set (Fin n → Real)) (f i))
  have hC0 :
      IsClosed C0 ∧
        Set.rayRecessionCone ℝ C0 = epigraph (Set.univ : Set (Fin n → Real)) k := by
    simpa only [C0] using
      (convexHull_union_epigraph_closed_recession_prod (f := f) (k := k)
        (hclosed := hclosed) (hproper := hproper) hk hm)
  have hrec_dir :
      (0, (1 : Real)) ∈ Set.rayRecessionCone ℝ C0 := by
    simpa [C0] using
      (zero_one_mem_rayRecessionCone_convexHull_union_epigraph (f := f) (k := k)
        (hclosed := hclosed) (hproper := hproper) hk hm)
  have hgreat :
      ConvexFunctionOn (Set.univ : Set (Fin n → Real)) fconv ∧
        (∀ i, fconv ≤ f i) ∧
        ∀ h : (Fin n → Real) → EReal,
          ConvexFunctionOn (Set.univ : Set (Fin n → Real)) h →
          (∀ i, h ≤ f i) → h ≤ fconv := by
    simpa [fconv] using (convexHullFunctionFamily_greatest_convex_minorant (f := f))
  have hsubset :
      C0 ⊆ epigraph (Set.univ : Set (Fin n → Real)) fconv := by
    simpa [C0] using
      (convexHull_union_subset_epigraph_of_le (f := f) (h := fconv)
        hgreat.1 hgreat.2.1)
  have hEq :
      epigraph (Set.univ : Set (Fin n → Real)) fconv = C0 :=
    epigraph_convexHullFunctionFamily_eq_convexHull hsubset hC0.1 hrec_dir
  have hline :
      ∀ t : Real, 0 ≤ t → (x, 0) + t • (0, (-1 : Real)) ∈ C0 := by
    intro t ht
    have hmem_epi :
        (x, -t) ∈ epigraph (Set.univ : Set (Fin n → Real)) fconv := by
      apply (mem_epigraph_univ_iff (f := fconv)).2
      have hle : (⊥ : EReal) ≤ (-t : Real) := bot_le
      simp [hbot]
    have hmem_C0 : (x, -t) ∈ C0 := by
      simpa [hEq] using hmem_epi
    simpa [smul_eq_mul, add_comm, add_left_comm, add_assoc] using hmem_C0
  have hC0ne : C0.Nonempty := ⟨(x, 0) + (0 : ℝ) • (0, (-1 : ℝ)), hline 0 le_rfl⟩
  have hC0conv : Convex ℝ C0 := convex_convexHull ℝ _
  have hrec0 : (0, (-1 : Real)) ∈ Set.rayRecessionCone ℝ C0 :=
    halfline_mem_recessionCone hC0ne hC0.1 hC0conv hline
  have hmem_k :
      (0, (-1 : Real)) ∈ epigraph (Set.univ : Set (Fin n → Real)) k := by
    simpa [hC0.2] using hrec0
  have hle_k : k 0 ≤ (-1 : EReal) :=
    (mem_epigraph_univ_iff (f := k)).1 hmem_k
  have hk0 : k 0 = (0 : EReal) := commonRecession_zero (hproper := hproper) (hk := hk) hm
  have hle_real : (0 : Real) ≤ (-1 : Real) := by
    have hle' : (0 : EReal) ≤ (-1 : EReal) := by simpa [hk0] using hle_k
    exact (EReal.coe_le_coe_iff).1 hle'
  linarith

end ReasLib.Analysis.Convex

/-- The convex hull function of a nonempty finite family of closed proper convex functions
with the same recession function `k` is closed and proper and has recession function `k`.
At every point, its value is attained by a convex combination of the family values
whose points have that point as their barycenter. -/
theorem convexHullFunctionFamily_closed_proper_recession_and_attained {n m : Nat}
    {f : Fin m → (Fin n → Real) → EReal} {k : (Fin n → Real) → EReal}
    (hclosed : ∀ i, ERealFunction.ClosedConvexFunction (f i))
    (hproper : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (f i))
    (hk :
      ∀ (i : Fin m) (y : Fin n → Real),
        k y = sSup { r : EReal | ∃ x : Fin n → Real, r = f i (x + y) - f i x })
    (hm : 0 < m) :
    let fconv : (Fin n → Real) → EReal := convexHullFunctionFamily f
    ERealFunction.ClosedConvexFunction fconv ∧
      ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) fconv ∧
      (∀ y : Fin n → Real,
        k y =
          sSup { r : EReal | ∃ x : Fin n → Real, r = fconv (x + y) - fconv x }) ∧
      (∀ x : Fin n → Real,
        ∃ (lam : Fin m → Real) (x' : Fin m → (Fin n → Real)),
          (∀ i, 0 ≤ lam i) ∧
          (Finset.univ.sum (fun i => lam i) = 1) ∧
          (Finset.univ.sum (fun i => lam i • x' i) = x) ∧
          fconv x =
            Finset.univ.sum (fun i => ((lam i : Real) : EReal) * f i (x' i))) := by
  classical
  intro fconv
  have hgreat :
      ConvexFunctionOn (Set.univ : Set (Fin n → Real)) fconv ∧
        (∀ i, fconv ≤ f i) ∧
        ∀ h : (Fin n → Real) → EReal,
          ConvexFunctionOn (Set.univ : Set (Fin n → Real)) h →
          (∀ i, h ≤ f i) → h ≤ fconv := by
    simpa [fconv] using (convexHullFunctionFamily_greatest_convex_minorant (f := f))
  have hconv : ConvexFunction fconv := by
    simpa [ConvexFunction] using hgreat.1
  have hC :
      ∀ i,
        Set.Nonempty (epigraph (Set.univ : Set (Fin n → Real)) (f i)) ∧
          IsClosed (epigraph (Set.univ : Set (Fin n → Real)) (f i)) ∧
          Convex ℝ (epigraph (Set.univ : Set (Fin n → Real)) (f i)) :=
    epigraph_family_closed_convex_nonempty (hclosed := hclosed) (hproper := hproper)
  let C0 : Set ((Fin n → Real) × Real) :=
    convexHull ℝ (⋃ i, epigraph (Set.univ : Set (Fin n → Real)) (f i))
  have hsubset_epi : C0 ⊆ epigraph (Set.univ : Set (Fin n → Real)) fconv := by
    simpa [C0] using
      (convexHull_union_subset_epigraph_of_le (f := f) (h := fconv)
        hgreat.1 hgreat.2.1)
  have hformula :
      ∀ x : Fin n → Real,
        fconv x =
          sInf { z : EReal |
            ∃ (lam : Fin m → Real) (x' : Fin m → (Fin n → Real)),
              (∀ i, 0 ≤ lam i) ∧
              (Finset.univ.sum (fun i => lam i) = 1) ∧
              (Finset.univ.sum (fun i => lam i • x' i) = x) ∧
              z = Finset.univ.sum (fun i => ((lam i : Real) : EReal) * f i (x' i)) } := by
    simpa [fconv] using
      (convexHullFunctionFamily_eq_sInf_convexCombination_univ (f := f) hproper)
  have hC0_closed_recession :
      IsClosed C0 ∧
        Set.rayRecessionCone ℝ C0 = epigraph (Set.univ : Set (Fin n → Real)) k := by
    simpa only [C0] using
      (convexHull_union_epigraph_closed_recession_prod (f := f) (k := k)
        (hclosed := hclosed) (hproper := hproper) hk hm)
  have hrec_dir :
      (0, (1 : Real)) ∈ Set.rayRecessionCone ℝ C0 := by
    simpa [C0] using
      (ReasLib.Analysis.Convex.zero_one_mem_rayRecessionCone_convexHull_union_epigraph (f := f) (k := k)
        (hclosed := hclosed) (hproper := hproper) hk hm)
  have hEq_epi :
      epigraph (Set.univ : Set (Fin n → Real)) fconv = C0 :=
    ReasLib.Analysis.Convex.epigraph_convexHullFunctionFamily_eq_convexHull hsubset_epi hC0_closed_recession.1 hrec_dir
  refine And.intro ?_ ?_
  · refine ⟨hconv, ?_⟩
    -- lower semicontinuity of `fconv` will follow from closedness of its epigraph
    -- identified with the convex hull of the epigraph family.
    have hclosed_epi :
        IsClosed (epigraph (Set.univ : Set (Fin n → Real)) fconv) := by
      simpa [hEq_epi] using hC0_closed_recession.1
    have hsub :
        ∀ α : Real, IsClosed {x | fconv x ≤ (α : EReal)} := by
      exact
        (lowerSemicontinuous_iff_closed_sublevel_iff_closed_epigraph (f := fconv)).2.2
          hclosed_epi
    have hls : LowerSemicontinuous fconv :=
      (lowerSemicontinuous_iff_closed_sublevel_iff_closed_epigraph (f := fconv)).1.2 hsub
    exact hls
  · -- properness, recession formula, and attainment use the closed convex hull
    -- of the epigraphs and the sInf/convex-combination formula.
    have hconv_on : ConvexFunctionOn (Set.univ : Set (Fin n → Real)) fconv := by
      simpa [ConvexFunction] using hconv
    have hC0ne : Set.Nonempty C0 := by
      let i0 : Fin m := ⟨0, hm⟩
      rcases (hC i0).1 with ⟨p, hp⟩
      have hne_union :
          (⋃ i, epigraph (Set.univ : Set (Fin n → Real)) (f i)).Nonempty := by
        refine ⟨p, ?_⟩
        exact Set.mem_iUnion.mpr ⟨i0, hp⟩
      simpa [C0] using (hne_union.convexHull (𝕜 := Real))
    have hne_epi : Set.Nonempty (epigraph (Set.univ : Set (Fin n → Real)) fconv) := by
      simpa [hEq_epi] using hC0ne
    have hnotbot : ∀ x : Fin n → Real, fconv x ≠ (⊥ : EReal) := by
      simpa [fconv] using
        (ReasLib.Analysis.Convex.convexHullFunctionFamily_ne_bot (f := f) (k := k) hclosed hproper hk hm)
    have hproper_fconv :
        ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) fconv := by
      refine ⟨hconv_on, hne_epi, ?_⟩
      intro x hx
      exact hnotbot x
    have hrec_fconv :
        Set.rayRecessionCone ℝ (epigraph (Set.univ : Set (Fin n → Real)) fconv) =
          epigraph (Set.univ : Set (Fin n → Real)) k := by
      simpa [hEq_epi] using hC0_closed_recession.2
    let k' : (Fin n → Real) → EReal :=
      fun y =>
        sSup { r : EReal | ∃ x : Fin n → Real, r = fconv (x + y) - fconv x }
    have hrec_k' :
        Set.rayRecessionCone ℝ (epigraph (Set.univ : Set (Fin n → Real)) fconv) =
          epigraph (Set.univ : Set (Fin n → Real)) k' := by
      let f' : Fin 1 → (Fin n → Real) → EReal := fun _ => fconv
      have hconv' :
          ∀ i, Convex ℝ (epigraph (Set.univ : Set (Fin n → Real)) (f' i)) := by
        intro i
        have hconv_on' : ConvexFunctionOn (Set.univ : Set (Fin n → Real)) fconv := by
          simpa [ConvexFunction] using hconv
        simpa [f'] using (convex_epigraph_of_convexFunctionOn (f := fconv) (hf := hconv_on'))
      have hproper' :
          ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (f' i) := by
        intro i
        simpa [f'] using hproper_fconv
      have hk' :
          ∀ (i : Fin 1) (y : Fin n → Real),
            k' y = sSup { r : EReal | ∃ x : Fin n → Real, r = f' i (x + y) - f' i x } := by
        intro i y
        rfl
      have hrec' :=
        (rayRecessionCone_epigraph_eq_epigraph_k (f := f') (k := k')
          (hconv := hconv') (hproper := hproper') hk') (0 : Fin 1)
      simpa only [f'] using hrec'
    have hEq_k :
        epigraph (Set.univ : Set (Fin n → Real)) k =
          epigraph (Set.univ : Set (Fin n → Real)) k' := by
      exact hrec_fconv.symm.trans hrec_k'
    rw [epigraph_univ_eq_realEpigraph, epigraph_univ_eq_realEpigraph] at hEq_k
    have hk_eq : k = k' :=
      le_antisymm (realEpigraph_subset_realEpigraph_iff.mp hEq_k.symm.subset)
        (realEpigraph_subset_realEpigraph_iff.mp hEq_k.subset)
    have hk_formula :
        ∀ y : Fin n → Real,
          k y =
            sSup { r : EReal | ∃ x : Fin n → Real, r = fconv (x + y) - fconv x } := by
      intro y
      simp [k', hk_eq]
    have hattain :
        ∀ x : Fin n → Real,
          ∃ (lam : Fin m → Real) (x' : Fin m → (Fin n → Real)),
            (∀ i, 0 ≤ lam i) ∧
            (Finset.univ.sum (fun i => lam i) = 1) ∧
            (Finset.univ.sum (fun i => lam i • x' i) = x) ∧
            fconv x =
              Finset.univ.sum (fun i => ((lam i : Real) : EReal) * f i (x' i)) := by
      intro x
      by_cases htop : fconv x = ⊤
      · let i0 : Fin m := ⟨0, hm⟩
        refine ⟨fun i => if i = i0 then 1 else 0, fun _ => x, ?_, ?_, ?_, ?_⟩
        · intro i
          by_cases h : i = i0 <;> simp [h]
        · classical
          simp [i0]
        · classical
          simp [i0]
        · have hle : fconv x ≤ f i0 x := hgreat.2.1 i0 x
          have hfi_top : f i0 x = ⊤ := top_unique (by simpa [htop] using hle)
          classical
          have hsum :
              Finset.univ.sum (fun i =>
                ((if i = i0 then 1 else 0 : Real) : EReal) * f i x) = f i0 x := by
            have hsum' :
                Finset.univ.sum (fun i =>
                  ((if i = i0 then 1 else 0 : Real) : EReal) * f i x) =
                  ((if i0 = i0 then 1 else 0 : Real) : EReal) * f i0 x := by
              refine Finset.sum_eq_single (s := Finset.univ) (a := i0)
                (f := fun i : Fin m =>
                  ((if i = i0 then 1 else 0 : Real) : EReal) * f i x) ?_ ?_
              · intro i hi hne
                simp [hne]
              · simp
            simpa using hsum'
          have hsum' : (⊤ : EReal) =
              Finset.univ.sum (fun i =>
                ((if i = i0 then 1 else 0 : Real) : EReal) * f i x) := by
            have hsum'' :
                Finset.univ.sum (fun i =>
                  ((if i = i0 then 1 else 0 : Real) : EReal) * f i x) = (⊤ : EReal) := by
              simpa [hfi_top] using hsum
            exact hsum''.symm
          simpa [htop] using hsum'
      · have hnotbot : fconv x ≠ (⊥ : EReal) := hnotbot x
        set μ : ℝ := (fconv x).toReal
        have hμ : (μ : EReal) = fconv x := by
          simpa [μ] using (EReal.coe_toReal htop hnotbot)
        have hmem_epi :
            (x, μ) ∈ epigraph (Set.univ : Set (Fin n → Real)) fconv := by
          apply (mem_epigraph_univ_iff (f := fconv)).2
          have hle : fconv x ≤ (μ : EReal) := by
            simp [hμ]
          exact hle
        have hmem_C0 : (x, μ) ∈ C0 := by
          simpa [hEq_epi] using hmem_epi
        rcases
            (mem_convexHull_union_epigraph_iff_fin_combo (f := f) (x := x) (μ := μ)).1
              hmem_C0 with
          ⟨m', idx, lam, x', μ', h0, hsum1, hsumx, hsumμ, hle⟩
        rcases merge_epigraph_combo_finset (f := f) (hf := hproper) (idx := idx)
            (lam := lam) (x' := x') (μ' := μ') h0 hsum1 hsumx hsumμ hle with
          ⟨s, lam', x'', μ'', h0', hsupport, hsum1', hsumx', hsumμ', hle'⟩
        have hsum1_univ : Finset.univ.sum (fun i => lam' i) = 1 := by
          classical
          have hsum1'' :
              Finset.univ.sum (fun i => lam' i) = s.sum (fun i => lam' i) := by
            have hsum1''' :
                s.sum (fun i => lam' i) = Finset.univ.sum (fun i => lam' i) := by
              refine Finset.sum_subset (s₁ := s) (s₂ := Finset.univ) ?_ ?_
              · intro i hi
                exact Finset.mem_univ i
              · intro i hi hnot
                exact hsupport i hnot
            exact hsum1'''.symm
          simpa [hsum1''] using hsum1'
        have hsumx_univ :
            Finset.univ.sum (fun i => lam' i • x'' i) = x := by
          classical
          have hsumx'' :
              Finset.univ.sum (fun i => lam' i • x'' i) =
                s.sum (fun i => lam' i • x'' i) := by
            have hsumx''' :
                s.sum (fun i => lam' i • x'' i) =
                  Finset.univ.sum (fun i => lam' i • x'' i) := by
              refine Finset.sum_subset (s₁ := s) (s₂ := Finset.univ) ?_ ?_
              · intro i hi
                exact Finset.mem_univ i
              · intro i hi hnot
                simp [hsupport i hnot]
            exact hsumx'''.symm
          simpa [hsumx''] using hsumx'
        have hsumμ_univ :
            Finset.univ.sum (fun i => lam' i * μ'' i) = μ := by
          classical
          have hsumμ'' :
              Finset.univ.sum (fun i => lam' i * μ'' i) =
                s.sum (fun i => lam' i * μ'' i) := by
            have hsumμ''' :
                s.sum (fun i => lam' i * μ'' i) =
                  Finset.univ.sum (fun i => lam' i * μ'' i) := by
              refine Finset.sum_subset (s₁ := s) (s₂ := Finset.univ) ?_ ?_
              · intro i hi
                exact Finset.mem_univ i
              · intro i hi hnot
                simp [hsupport i hnot]
            exact hsumμ'''.symm
          simpa [hsumμ''] using hsumμ'
        have hmemB :
            Finset.univ.sum (fun i => ((lam' i : Real) : EReal) * f i (x'' i)) ∈
              { z : EReal |
                ∃ (lam : Fin m → Real) (x' : Fin m → (Fin n → Real)),
                  (∀ i, 0 ≤ lam i) ∧
                  (Finset.univ.sum (fun i => lam i) = 1) ∧
                  (Finset.univ.sum (fun i => lam i • x' i) = x) ∧
                  z = Finset.univ.sum (fun i => ((lam i : Real) : EReal) * f i (x' i)) } := by
          exact ⟨lam', x'', h0', hsum1_univ, hsumx_univ, rfl⟩
        have hle_fconv :
            fconv x ≤
              Finset.univ.sum (fun i => ((lam' i : Real) : EReal) * f i (x'' i)) := by
          have hle := sInf_le hmemB
          have hformula_x := hformula x
          simpa [hformula_x] using hle
        have hsum_le :
            Finset.univ.sum (fun i => ((lam' i : Real) : EReal) * f i (x'' i)) ≤
              Finset.univ.sum (fun i => ((lam' i : Real) : EReal) * (μ'' i : EReal)) := by
          classical
          refine Finset.sum_le_sum ?_
          intro i hi
          have hcoeff : (0 : EReal) ≤ ((lam' i : Real) : EReal) := by
            exact (EReal.coe_le_coe_iff).2 (h0' i)
          exact mul_le_mul_of_nonneg_left (hle' i) hcoeff
        have hsumμ_univ' :
            Finset.univ.sum (fun i => ((lam' i : Real) : EReal) * (μ'' i : EReal)) =
              (μ : EReal) := by
          have hsumμ_univ_coe' :
              Finset.univ.sum (fun i => ((lam' i : Real) : EReal) * (μ'' i : EReal)) =
                ((Finset.univ.sum (fun i => lam' i * μ'' i) : Real) : EReal) := by
            classical
            refine Finset.induction_on (s := (Finset.univ : Finset (Fin m))) ?h0 ?hstep
            · simp
            · intro a s ha hs
              simp [Finset.sum_insert, ha, EReal.coe_add, EReal.coe_mul]
              rw [hs]
          have hsumμ_univ_coe :
              ((Finset.univ.sum (fun i => lam' i * μ'' i) : Real) : EReal) = (μ : EReal) := by
            exact congrArg (fun r : Real => (r : EReal)) hsumμ_univ
          exact hsumμ_univ_coe'.trans hsumμ_univ_coe
        have hle_sum :
            Finset.univ.sum (fun i => ((lam' i : Real) : EReal) * f i (x'' i)) ≤ (μ : EReal) := by
          simpa [hsumμ_univ'] using hsum_le
        have hsum_eq :
            fconv x =
              Finset.univ.sum (fun i => ((lam' i : Real) : EReal) * f i (x'' i)) := by
          have hle' : Finset.univ.sum (fun i => ((lam' i : Real) : EReal) * f i (x'' i)) ≤
              fconv x := by
            simpa [hμ] using hle_sum
          exact le_antisymm hle_fconv hle'
        exact ⟨lam', x'', h0', hsum1_univ, hsumx_univ, hsum_eq⟩
    exact ⟨hproper_fconv, hk_formula, hattain⟩

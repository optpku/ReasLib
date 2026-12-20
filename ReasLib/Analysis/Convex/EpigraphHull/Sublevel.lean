/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Weiran Shi, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.EpigraphHull
public import ReasLib.Analysis.Convex.Sublinear.EReal
public import Mathlib.Topology.Algebra.Module.Basic
import ReasLib.Analysis.Convex.Sublevel

/-!
# Unit sublevels of convex hulls of functions

For a family of nonnegative positively homogeneous extended-real functions
on `ℝⁿ`, the closure of the unit sublevel of the function hull is the
closed convex hull of the union of the individual unit sublevels.
The epigraph argument uses upward closure in the height coordinate and
positive scaling to move points at heights just above one to height one.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 16.
-/

public section

open scoped BigOperators Pointwise Topology
open Filter Set

/-- Raising the second coordinate preserves membership in the convex hull of a union of epigraphs. -/
lemma ERealConvex.mem_epigraphHull_of_le_height {n : ℕ} {ι : Sort _}
    {g : ι → (Fin n → ℝ) → EReal} {x : Fin n → ℝ} {μ μ' : ℝ}
    (hmem :
      (x, μ) ∈
        convexHull ℝ (⋃ i, epigraph (S := (Set.univ : Set (Fin n → ℝ))) (g i)))
    (hle : μ ≤ μ') :
    (x, μ') ∈
      convexHull ℝ (⋃ i, epigraph (S := (Set.univ : Set (Fin n → ℝ))) (g i)) := by
  classical
  rcases
      (mem_convexHull_union_epigraph_iff_fin_combo (f := g) (x := x) (μ := μ)).1 hmem with
    ⟨m, idx, lam, x', μ0, hlam, hsum1, hsumx, hsumμ, hleμ⟩
  let δ : ℝ := μ' - μ
  have hδ : 0 ≤ δ := sub_nonneg.mpr hle
  let μ1 : Fin m → ℝ := fun i ↦ μ0 i + δ
  have hsumμ' : Finset.univ.sum (fun i ↦ lam i * μ1 i) = μ' := by
    have hsumδ :
        Finset.univ.sum (fun i ↦ lam i * δ) =
          (Finset.univ.sum fun i ↦ lam i) * δ := by
      simpa using (Finset.sum_mul (s := Finset.univ) (f := lam) (a := δ)).symm
    calc
      Finset.univ.sum (fun i ↦ lam i * μ1 i) =
          Finset.univ.sum (fun i ↦ lam i * μ0 i) +
            Finset.univ.sum (fun i ↦ lam i * δ) := by
          simp [μ1, mul_add, Finset.sum_add_distrib]
      _ = μ + (Finset.univ.sum fun i ↦ lam i) * δ := by
          simp [hsumμ, hsumδ]
      _ = μ + δ := by simp [hsum1]
      _ = μ' := by simp [δ]
  have hleμ' : ∀ i, g (idx i) (x' i) ≤ (μ1 i : EReal) := by
    intro i
    have hμle : (μ0 i : EReal) ≤ (μ1 i : EReal) := by
      exact (EReal.coe_le_coe_iff).2 (by linarith [hδ])
    exact le_trans (hleμ i) hμle
  exact
    (mem_convexHull_union_epigraph_iff_fin_combo (f := g) (x := x) (μ := μ')).2
      ⟨m, idx, lam, x', μ1, hlam, hsum1, hsumx, hsumμ', hleμ'⟩

/-- A small epigraph height above `1` appears in the convex hull of the union of epigraphs. -/
lemma ERealConvex.exists_epigraphHull_height_lt_one_add {n : ℕ} {ι : Sort _}
    (g : ι → (Fin n → ℝ) → EReal) {xStar : Fin n → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hle : convexHullFunctionFamily g xStar ≤ (1 : EReal)) :
    ∃ μ : ℝ, μ < 1 + ε ∧
      (xStar, μ) ∈
        convexHull ℝ (⋃ i, epigraph (S := (Set.univ : Set (Fin n → ℝ))) (g i)) := by
  classical
  let A : Set EReal :=
    (fun μ : ℝ ↦ (μ : EReal)) ''
      {μ : ℝ |
        (xStar, μ) ∈
          convexHull ℝ (⋃ i, epigraph (S := (Set.univ : Set (Fin n → ℝ))) (g i))}
  have hdef : convexHullFunctionFamily g xStar = sInf A := by
    simp [convexHullFunctionFamily, A]
  have hlt1 : ((1 : ℝ) : EReal) < ((1 + ε : ℝ) : EReal) := by
    exact (EReal.coe_lt_coe_iff).2 (by linarith)
  have hlt : sInf A < ((1 + ε : ℝ) : EReal) := by
    have hle' : convexHullFunctionFamily g xStar ≤ (1 : EReal) := hle
    have hlt' : convexHullFunctionFamily g xStar < ((1 + ε : ℝ) : EReal) :=
      lt_of_le_of_lt hle' hlt1
    simpa [hdef] using hlt'
  have hexists : ∃ a ∈ A, a < ((1 + ε : ℝ) : EReal) := by
    by_contra hcontra
    push_neg at hcontra
    have hle' : ((1 + ε : ℝ) : EReal) ≤ sInf A := by
      refine le_sInf ?_
      intro a ha
      exact hcontra a ha
    have : ((1 + ε : ℝ) : EReal) < ((1 + ε : ℝ) : EReal) := lt_of_le_of_lt hle' hlt
    exact (lt_irrefl _ this)
  rcases hexists with ⟨a, haA, hltA⟩
  rcases haA with ⟨μ, hμ, rfl⟩
  have hμlt : μ < 1 + ε := (EReal.coe_lt_coe_iff).1 hltA
  exact ⟨μ, hμlt, hμ⟩

/-- Scaling preserves membership in the convex hull of a union of epigraphs. -/
lemma ERealConvex.smul_mem_epigraphHull {n : ℕ} {ι : Sort _}
    {g : ι → (Fin n → ℝ) → EReal} (hpos : ∀ i, PositivelyHomogeneous (g i))
    {x : Fin n → ℝ} {μ t : ℝ} (ht : 0 < t)
    (hmem :
      (x, μ) ∈
        convexHull ℝ (⋃ i, epigraph (S := (Set.univ : Set (Fin n → ℝ))) (g i))) :
    (t • x, t * μ) ∈
      convexHull ℝ (⋃ i, epigraph (S := (Set.univ : Set (Fin n → ℝ))) (g i)) := by
  classical
  rcases
      (mem_convexHull_union_epigraph_iff_fin_combo (f := g) (x := x) (μ := μ)).1 hmem with
    ⟨m, idx, lam, x', μ', hlam, hsum1, hsumx, hsumμ, hleμ⟩
  let x'' : Fin m → (Fin n → ℝ) := fun i ↦ t • x' i
  let μ'' : Fin m → ℝ := fun i ↦ t * μ' i
  have hsumx' : Finset.univ.sum (fun i ↦ lam i • x'' i) = t • x := by
    calc
      Finset.univ.sum (fun i ↦ lam i • x'' i) =
          Finset.univ.sum (fun i ↦ t • (lam i • x' i)) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            simp [x'', smul_smul, mul_comm]
      _ = t • Finset.univ.sum (fun i ↦ lam i • x' i) := by
            simpa using
              (Finset.smul_sum (s := Finset.univ) (f := fun i ↦ lam i • x' i) (r := t)).symm
      _ = t • x := by
            simp [hsumx]
  have hsumμ' : Finset.univ.sum (fun i ↦ lam i * μ'' i) = t * μ := by
    calc
      Finset.univ.sum (fun i ↦ lam i * μ'' i) =
          Finset.univ.sum (fun i ↦ (lam i * μ' i) * t) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            simp [μ'', mul_comm, mul_left_comm]
      _ = (Finset.univ.sum fun i ↦ lam i * μ' i) * t := by
            simpa using
              (Finset.sum_mul (s := Finset.univ) (f := fun i ↦ lam i * μ' i) (a := t)).symm
      _ = t * μ := by
            simp [hsumμ, mul_comm]
  have hleμ' : ∀ i, g (idx i) (x'' i) ≤ (μ'' i : EReal) := by
    intro i
    have ht' : (0 : EReal) ≤ (t : EReal) :=
      (EReal.coe_le_coe_iff).2 (le_of_lt ht)
    have hpos' : g (idx i) (x'' i) = (t : EReal) * g (idx i) (x' i) := by
      simpa [x''] using (hpos (idx i) (x' i) t ht)
    have hle' : (t : EReal) * g (idx i) (x' i) ≤ (t : EReal) * (μ' i : EReal) :=
      mul_le_mul_of_nonneg_left (hleμ i) ht'
    calc
      g (idx i) (x'' i) = (t : EReal) * g (idx i) (x' i) := hpos'
      _ ≤ (t : EReal) * (μ' i : EReal) := hle'
      _ = (μ'' i : EReal) := by
            simp [μ'']
  exact
    (mem_convexHull_union_epigraph_iff_fin_combo (f := g) (x := t • x) (μ := t * μ)).2
      ⟨m, idx, lam, x'', μ'', hlam, hsum1, hsumx', hsumμ', hleμ'⟩

/-- The `μ = 1` slice of a convex hull of epigraphs lies in the closure of the hull of slices. -/
lemma ERealConvex.epigraphHull_slice_one_subset_closed_hull
    {n : ℕ} {ι : Sort _} {g : ι → (Fin n → ℝ) → EReal}
    (hpos : ∀ i, PositivelyHomogeneous (g i))
    (hnonneg : ∀ i x, (0 : EReal) ≤ g i x) :
    {xStar : Fin n → ℝ |
      (xStar, (1 : ℝ)) ∈
        convexHull ℝ (⋃ i, epigraph (S := (Set.univ : Set (Fin n → ℝ))) (g i))} ⊆
      closure
        (convexHull ℝ (⋃ i, {xStar : Fin n → ℝ | g i xStar ≤ (1 : EReal)})) := by
  intro xStar hxStar
  classical
  rcases
      (mem_convexHull_union_epigraph_iff_fin_combo (f := g) (x := xStar) (μ := 1)).1
        hxStar with
    ⟨m, idx, lam, x', μ', hlam, hsum1, hsumx, hsumμ, hleμ⟩
  have hμnonneg : ∀ i, 0 ≤ μ' i := by
    intro i
    have h0le : (0 : EReal) ≤ g (idx i) (x' i) := hnonneg (idx i) (x' i)
    have hle : (0 : EReal) ≤ (μ' i : EReal) := le_trans h0le (hleμ i)
    exact (EReal.coe_le_coe_iff).1 hle
  let K : Set (Fin n → ℝ) :=
    convexHull ℝ (⋃ i, {xStar : Fin n → ℝ | g i xStar ≤ (1 : EReal)})
  have hmemK : ∀ ε : ℝ, ε > 0 → ((1 + ε)⁻¹) • xStar ∈ K := by
    intro ε hε
    let μ'' : Fin m → ℝ := fun i ↦ μ' i + ε
    have hμ''pos : ∀ i, 0 < μ'' i := by
      intro i
      have hμ' := hμnonneg i
      linarith
    let y : Fin m → (Fin n → ℝ) := fun i ↦ (μ'' i)⁻¹ • x' i
    let w : Fin m → ℝ := fun i ↦ (1 + ε)⁻¹ * (lam i * μ'' i)
    have hμ''le : ∀ i, (μ' i : EReal) ≤ (μ'' i : EReal) := by
      intro i
      exact (EReal.coe_le_coe_iff).2 (by linarith [hμnonneg i, hε])
    have hy : ∀ i, y i ∈ (⋃ i, {xStar : Fin n → ℝ | g i xStar ≤ (1 : EReal)}) := by
      intro i
      have hleμ'' : g (idx i) (x' i) ≤ (μ'' i : EReal) := le_trans (hleμ i) (hμ''le i)
      have hmem_epi :
          (x' i, μ'' i) ∈ epigraph (S := (Set.univ : Set (Fin n → ℝ))) (g (idx i)) := by
        simpa [mem_epigraph_univ_iff] using hleμ''
      have hmem_epi' :
          ((μ'' i)⁻¹ • x' i, (μ'' i)⁻¹ * μ'' i) ∈
            epigraph (S := (Set.univ : Set (Fin n → ℝ))) (g (idx i)) := by
        exact
          epigraph_cone_of_posHom (hpos (idx i)) _ (inv_pos.mpr (hμ''pos i))
            ⟨(x' i, μ'' i), hmem_epi, rfl⟩
      have hne : μ'' i ≠ 0 := ne_of_gt (hμ''pos i)
      have hle1 : g (idx i) (y i) ≤ (1 : EReal) := by
        have hle' :
            g (idx i) (y i) ≤ ((μ'' i)⁻¹ * μ'' i : EReal) := by
          simpa [y, mem_epigraph_univ_iff] using hmem_epi'
        have hmu : (μ'' i)⁻¹ * μ'' i = (1 : ℝ) := by
          simpa using (inv_mul_cancel₀ hne)
        have hmulE : (μ'' i : EReal)⁻¹ * (μ'' i : EReal) = (1 : EReal) := by
          calc
            (μ'' i : EReal)⁻¹ * (μ'' i : EReal) =
                ((μ'' i)⁻¹ : EReal) * (μ'' i : EReal) := by
                  simp
            _ = ((μ'' i)⁻¹ * μ'' i : ℝ) := by
                  exact (EReal.coe_mul (μ'' i)⁻¹ (μ'' i)).symm
            _ = (1 : EReal) := by
                  simp [hmu]
        calc
          g (idx i) (y i) ≤ (μ'' i : EReal)⁻¹ * (μ'' i : EReal) := by
            exact hle'
          _ = (1 : EReal) := hmulE
      exact Set.mem_iUnion.2 ⟨idx i, by simpa [y] using hle1⟩
    have hw0 : ∀ i, 0 ≤ w i := by
      intro i
      have h1 : 0 ≤ (1 + ε)⁻¹ := by
        exact le_of_lt (inv_pos.mpr (by linarith))
      have h2 : 0 ≤ lam i * μ'' i := mul_nonneg (hlam i) (le_of_lt (hμ''pos i))
      exact mul_nonneg h1 h2
    have hsumμ'' : Finset.univ.sum (fun i ↦ lam i * μ'' i) = 1 + ε := by
      have hsumε :
          Finset.univ.sum (fun i ↦ lam i * ε) =
            (Finset.univ.sum fun i ↦ lam i) * ε := by
        simpa using (Finset.sum_mul (s := Finset.univ) (f := lam) (a := ε)).symm
      calc
        Finset.univ.sum (fun i ↦ lam i * μ'' i) =
            Finset.univ.sum (fun i ↦ lam i * μ' i + lam i * ε) := by
              refine Finset.sum_congr rfl ?_
              intro i _
              simp [μ'', mul_add]
        _ = Finset.univ.sum (fun i ↦ lam i * μ' i) +
              Finset.univ.sum (fun i ↦ lam i * ε) := by
              simp [Finset.sum_add_distrib]
        _ = 1 + ε := by
              calc
                Finset.univ.sum (fun i ↦ lam i * μ' i) +
                    Finset.univ.sum (fun i ↦ lam i * ε) =
                    1 + (Finset.univ.sum fun i ↦ lam i) * ε := by
                      simp [hsumμ, hsumε]
                _ = 1 + ε := by simp [hsum1]
    have hsumw : (∑ i, w i) = 1 := by
      have hne : (1 + ε) ≠ 0 := by linarith
      calc
        (∑ i, w i) = (1 + ε)⁻¹ * ∑ i, lam i * μ'' i := by
          simpa [w, mul_comm, mul_left_comm, mul_assoc] using
            (Finset.mul_sum (a := (1 + ε)⁻¹) (f := fun i ↦ lam i * μ'' i)
              (s := Finset.univ)).symm
        _ = (1 + ε)⁻¹ * (1 + ε) := by simp [hsumμ'']
        _ = 1 := by simp [hne]
    have hsumy : (∑ i, w i • y i) = ((1 + ε)⁻¹) • xStar := by
      have hμ''ne : ∀ i, μ'' i ≠ 0 := by
        intro i
        exact ne_of_gt (hμ''pos i)
      calc
        (∑ i, w i • y i) =
            ∑ i, (1 + ε)⁻¹ • (lam i • x' i) := by
              refine Finset.sum_congr rfl ?_
              intro i _
              have hne := hμ''ne i
              calc
                w i • y i =
                    ((1 + ε)⁻¹ * (lam i * μ'' i)) • ((μ'' i)⁻¹ • x' i) := by rfl
                _ = ((1 + ε)⁻¹ * lam i) • x' i := by
                      calc
                        ((1 + ε)⁻¹ * (lam i * μ'' i)) • ((μ'' i)⁻¹ • x' i) =
                            ((1 + ε)⁻¹ * (lam i * μ'' i) * (μ'' i)⁻¹) • x' i := by
                              simp [smul_smul, mul_assoc]
                        _ = ((1 + ε)⁻¹ * lam i) • x' i := by
                              simp [mul_assoc, mul_left_comm, mul_comm, hne]
                _ = (1 + ε)⁻¹ • (lam i • x' i) := by
                      simp [smul_smul]
        _ = (1 + ε)⁻¹ • ∑ i, lam i • x' i := by
            simpa using
              (Finset.smul_sum (s := Finset.univ) (r := (1 + ε)⁻¹)
                (f := fun i ↦ lam i • x' i)).symm
        _ = (1 + ε)⁻¹ • xStar := by simp [hsumx]
    have hmem :
        ((1 + ε)⁻¹) • xStar ∈
          convexHull ℝ (⋃ i, {xStar : Fin n → ℝ | g i xStar ≤ (1 : EReal)}) := by
      refine (mem_convexHull_iff_exists_fintype (R := ℝ)
        (s := ⋃ i, {xStar : Fin n → ℝ | g i xStar ≤ (1 : EReal)})
        (x := ((1 + ε)⁻¹) • xStar)).2 ?_
      refine ⟨Fin m, inferInstance, w, y, ?_, ?_, ?_, ?_⟩
      · intro i
        simpa using hw0 i
      · simpa using hsumw
      · intro i
        simpa using hy i
      · simpa using hsumy
    simpa [K] using hmem
  have hlim :
      Tendsto (fun ε : ℝ ↦ ((1 + ε)⁻¹) • xStar) (𝓝[>] (0 : ℝ)) (𝓝 xStar) := by
    have hcont_add : ContinuousAt (fun ε : ℝ ↦ (1 + ε)) 0 := by
      exact continuousAt_const.add continuousAt_id
    have hcont_inv' : ContinuousAt (fun t : ℝ ↦ t⁻¹) ((1 : ℝ) + 0) := by
      simp
    have hcont_inv : ContinuousAt (fun ε : ℝ ↦ (1 + ε)⁻¹) 0 :=
      hcont_inv'.comp hcont_add
    have hcont :
        ContinuousAt (fun ε : ℝ ↦ ((1 + ε)⁻¹) • xStar) 0 :=
      hcont_inv.smul continuousAt_const
    have hlim0 :
        Tendsto (fun ε : ℝ ↦ ((1 + ε)⁻¹) • xStar) (𝓝 (0 : ℝ)) (𝓝 xStar) := by
      simpa using hcont.tendsto
    exact hlim0.mono_left nhdsWithin_le_nhds
  have hmem_event :
      ∀ᶠ ε in (𝓝[>] (0 : ℝ)), ((1 + ε)⁻¹) • xStar ∈ K := by
    have hpos_event : ∀ᶠ ε in (𝓝[>] (0 : ℝ)), ε ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    refine hpos_event.mono ?_
    intro ε hε
    have hε' : 0 < ε := by simpa using hε
    exact hmemK ε hε'
  have hxStar : xStar ∈ closure K := mem_closure_of_tendsto hlim hmem_event
  simpa [K] using hxStar

/-- Normalize a convex-hull epigraph point at height `1 + ε` to the level-1 sublevel hull,
landing in the closure. -/
lemma ERealConvex.inv_smul_mem_closed_hull_unitSublevels
    {n : ℕ} {ι : Sort _} {g : ι → (Fin n → ℝ) → EReal}
    (hpos : ∀ i, PositivelyHomogeneous (g i))
    (hnonneg : ∀ i x, (0 : EReal) ≤ g i x) {xStar : Fin n → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hmem :
      (xStar, 1 + ε) ∈
        convexHull ℝ (⋃ i, epigraph (S := (Set.univ : Set (Fin n → ℝ))) (g i))) :
    ((1 + ε)⁻¹) • xStar ∈
      closure
        (convexHull ℝ (⋃ i, {xStar : Fin n → ℝ | g i xStar ≤ (1 : EReal)})) := by
  have hpos_eps : 0 < 1 + ε := by linarith
  have ht : 0 < (1 + ε)⁻¹ := by
    simpa using (inv_pos.mpr hpos_eps)
  have hmem' :
      ((1 + ε)⁻¹ • xStar, (1 : ℝ)) ∈
        convexHull ℝ (⋃ i, epigraph (S := (Set.univ : Set (Fin n → ℝ))) (g i)) := by
    have hmem'' :=
      ERealConvex.smul_mem_epigraphHull (g := g) hpos (x := xStar) (μ := 1 + ε)
        (t := (1 + ε)⁻¹) ht hmem
    have hne : (1 + ε) ≠ 0 := by
      exact ne_of_gt hpos_eps
    have hmul : (1 + ε)⁻¹ * (1 + ε) = (1 : ℝ) := by
      simpa using (inv_mul_cancel₀ hne)
    simpa [hmul] using hmem''
  exact
    (ERealConvex.epigraphHull_slice_one_subset_closed_hull
      (g := g) hpos hnonneg) hmem'

/-- For nonnegative positively homogeneous functions, the unit sublevel of the function
hull lies in the closed convex hull of the individual unit sublevels. -/
theorem ERealConvex.mem_closed_hull_unitSublevels_of_hull_le_one {n : ℕ} {ι : Sort _}
    (g : ι → (Fin n → ℝ) → EReal)
    (hpos : ∀ i, PositivelyHomogeneous (g i))
    (hnonneg : ∀ i x, (0 : EReal) ≤ g i x)
    {xStar : Fin n → ℝ} (hle : convexHullFunctionFamily g xStar ≤ (1 : EReal)) :
    xStar ∈ closure (convexHull ℝ (⋃ i, {x : Fin n → ℝ | g i x ≤ (1 : EReal)})) := by
  let K : Set (Fin n → ℝ) :=
    convexHull ℝ (⋃ i, {x : Fin n → ℝ | g i x ≤ (1 : EReal)})
  have hmemK : ∀ ε : ℝ, ε > 0 → ((1 + ε)⁻¹) • xStar ∈ closure K := by
    intro ε hε
    obtain ⟨μ, hμlt, hmem⟩ :=
      ERealConvex.exists_epigraphHull_height_lt_one_add g hε hle
    have hmem' :
        (xStar, 1 + ε) ∈
          convexHull ℝ (⋃ i, epigraph (S := (Set.univ : Set (Fin n → ℝ))) (g i)) := by
      refine
        ERealConvex.mem_epigraphHull_of_le_height (g := g) (x := xStar) (μ := μ)
          (μ' := 1 + ε) hmem ?_
      linarith
    have hnorm :
        ((1 + ε)⁻¹) • xStar ∈
          closure
            (convexHull ℝ (⋃ i, {xStar : Fin n → ℝ | g i xStar ≤ (1 : EReal)})) := by
      exact
        ERealConvex.inv_smul_mem_closed_hull_unitSublevels
          (g := g) hpos hnonneg hε hmem'
    simpa [K] using hnorm
  have hlim :
      Tendsto (fun ε : ℝ => ((1 + ε)⁻¹) • xStar) (𝓝[>] (0 : ℝ)) (𝓝 xStar) := by
    have hcont_add : ContinuousAt (fun ε : ℝ => (1 + ε)) 0 := by
      exact continuousAt_const.add continuousAt_id
    have hcont_inv' : ContinuousAt (fun t : ℝ => t⁻¹) ((1 : ℝ) + 0) := by
      have hne : ((1 : ℝ) + 0) ≠ 0 := by simp
      exact continuousAt_inv₀ hne
    have hcont_inv : ContinuousAt (fun ε : ℝ => (1 + ε)⁻¹) 0 :=
      hcont_inv'.comp hcont_add
    have hcont :
        ContinuousAt (fun ε : ℝ => ((1 + ε)⁻¹) • xStar) 0 :=
      hcont_inv.smul continuousAt_const
    have hlim0 :
        Tendsto (fun ε : ℝ => ((1 + ε)⁻¹) • xStar) (𝓝 (0 : ℝ)) (𝓝 xStar) := by
      simpa using hcont.tendsto
    exact hlim0.mono_left nhdsWithin_le_nhds
  have hmem_event :
      ∀ᶠ ε in (𝓝[>] (0 : ℝ)),
        ((1 + ε)⁻¹) • xStar ∈ closure K := by
    have hpos_event : ∀ᶠ ε in (𝓝[>] (0 : ℝ)), ε ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    refine hpos_event.mono ?_
    intro ε hε
    have hε' : 0 < ε := by simpa using hε
    exact hmemK ε hε'
  exact isClosed_closure.mem_of_tendsto hlim hmem_event

/-- For nonnegative positively homogeneous functions, the closure of the unit sublevel of
their function hull is the closed convex hull of the individual unit sublevels. -/
theorem ERealConvex.closure_hull_unitSublevel_eq_closed_hull {n : ℕ} {ι : Sort _}
    (g : ι → (Fin n → ℝ) → EReal)
    (hpos : ∀ i, PositivelyHomogeneous (g i))
    (hnonneg : ∀ i x, (0 : EReal) ≤ g i x) :
    closure {x : Fin n → ℝ | convexHullFunctionFamily g x ≤ (1 : EReal)} =
      closure (convexHull ℝ (⋃ i, {x : Fin n → ℝ | g i x ≤ (1 : EReal)})) := by
  have hminor := convexHullFunctionFamily_greatest_convex_minorant g
  apply le_antisymm
  · apply closure_minimal _ isClosed_closure
    intro x hx
    exact ERealConvex.mem_closed_hull_unitSublevels_of_hull_le_one g hpos hnonneg hx
  · apply closure_mono
    apply convexHull_min
    · intro x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact ((hminor.2.1 i) x).trans hi
    · exact (convexFunction_level_sets_convex hminor.1 (1 : EReal)).2

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yifan Bai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.Algebra.Ring.Real
public import ReasLib.Data.EReal.Function
public import ReasLib.Analysis.Convex.FunctionOn
public import ReasLib.Analysis.Convex.ProperFunctionOn
import ReasLib.Analysis.Convex.PartialInfimum
public import ReasLib.Analysis.Convex.HomogeneousHull
import ReasLib.Data.EReal.FiniteSum
import Mathlib.Analysis.Convex.Combination
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Convex hulls of epigraphs

Taking the infimum of each vertical section of a convex hull of epigraphs gives the greatest
convex minorant of a function or a family of functions. The module gives formulas using finite
convex combinations, treats extended-real boundary cases, and relates the construction to
positive homogeneity. The epigraph of `x ↦ 1 / (1 + |x|)` shows that convex hull and closure
can yield different sets when applied in opposite orders.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 5.
-/

namespace ReasLib.Analysis.Convex

/-- If the values of an extended-real function at `a` and `b` are at most the real height `r`,
then every point at height `r` with horizontal coordinate in `[a, b]` belongs to the convex hull
of its real-height epigraph. -/
public theorem mem_convexHull_realEpigraph_of_mem_Icc {f : ℝ → EReal} {a b x r : ℝ}
    (hx : x ∈ Set.Icc a b) (ha : f a ≤ (r : EReal)) (hb : f b ≤ (r : EReal)) :
    (x, r) ∈ convexHull ℝ (realEpigraph f) := by
  rw [← segment_eq_Icc (hx.1.trans hx.2), segment_eq_image_lineMap] at hx
  obtain ⟨t, ht, htx⟩ := hx
  have hline : AffineMap.lineMap (a, r) (b, r) t = (x, r) := by
    apply Prod.ext
    · simpa only [AffineMap.lineMap_apply_module, Prod.fst_add, Prod.smul_def] using htx
    · simpa only [AffineMap.lineMap_apply_module, Prod.snd_add, Prod.smul_def] using
        (AffineMap.lineMap_same_apply r t)
  rw [← hline]
  exact (convex_convexHull ℝ (realEpigraph f)).lineMap_mem
    (subset_convexHull ℝ (realEpigraph f) (mem_realEpigraph.mpr ha))
    (subset_convexHull ℝ (realEpigraph f) (mem_realEpigraph.mpr hb)) ht

/-- The real function `x ↦ 1 / (1 + |x|)`. -/
@[expose] public noncomputable def invOneAddAbs (x : ℝ) : ℝ :=
  1 / (1 + |x|)

/-- The real-height epigraph of `x ↦ 1 / (1 + |x|)` in the real plane. -/
public noncomputable abbrev invOneAddAbsEpigraph : Set (ℝ × ℝ) :=
  realEpigraph fun x : ℝ ↦ (invOneAddAbs x : EReal)

/-- A point belongs to the reciprocal epigraph exactly when its height is at least
`1 / (1 + |x|)`, where `x` is its horizontal coordinate. -/
@[simp]
public theorem mem_invOneAddAbsEpigraph_iff (p : ℝ × ℝ) :
    p ∈ invOneAddAbsEpigraph ↔ 1 / (1 + |p.1|) ≤ p.2 := by
  rcases p with ⟨x, r⟩
  exact mem_realEpigraph.trans EReal.coe_le_coe_iff

/-- The real-height epigraph of `x ↦ 1 / (1 + |x|)` is closed. -/
public theorem isClosed_invOneAddAbsEpigraph :
    IsClosed invOneAddAbsEpigraph := by
  -- The defining inequality compares two continuous functions on the plane.
  have hden : Continuous fun p : ℝ × ℝ ↦ 1 + |p.1| :=
    continuous_const.add continuous_fst.abs
  have hcont : Continuous fun p : ℝ × ℝ ↦ 1 / (1 + |p.1|) :=
    continuous_const.div hden fun p ↦ ne_of_gt (show 0 < 1 + |p.1| by positivity)
  have hset : invOneAddAbsEpigraph = {p : ℝ × ℝ | 1 / (1 + |p.1|) ≤ p.2} :=
    Set.ext mem_invOneAddAbsEpigraph_iff
  rw [hset]
  exact isClosed_le hcont continuous_snd

/-- Every point of the reciprocal epigraph has strictly positive height. -/
private lemma snd_pos_of_mem_invOneAddAbsEpigraph (p : ℝ × ℝ)
    (hp : p ∈ invOneAddAbsEpigraph) : 0 < p.2 := by
  rw [mem_invOneAddAbsEpigraph_iff] at hp
  exact (one_div_pos.mpr (by positivity)).trans_le hp

/-- Every point of the open upper half-plane belongs to the convex hull of the reciprocal
epigraph. -/
private lemma mem_convexHull_invOneAddAbsEpigraph_of_mem_upperHalfPlane (p : ℝ × ℝ)
    (hp : p ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ)) :
    p ∈ convexHull ℝ invOneAddAbsEpigraph := by
  rcases p with ⟨x, r⟩
  have hr : 0 < r := (Set.mem_prod.mp hp).2
  let M : ℝ := max (|x| + 1) (1 / r)
  have hMr : 1 / r ≤ M := le_max_right (|x| + 1) (1 / r)
  have hM_pos : 0 < M := (one_div_pos.mpr hr).trans_le hMr
  have hx_abs_lt_M : |x| < M := by
    have hleft : |x| + 1 ≤ M := le_max_left (|x| + 1) (1 / r)
    linarith
  have hx : x ∈ Set.Icc (-M) M :=
    ⟨(abs_lt.mp hx_abs_lt_M).1.le, (abs_lt.mp hx_abs_lt_M).2.le⟩
  -- At both endpoints the function is below the chosen height.
  have hsmall : 1 / (1 + M) < r := by
    have hden_pos : 0 < 1 + M := by linarith
    exact (one_div_lt hden_pos hr).mpr (by linarith)
  have hM_abs : |M| = M := abs_of_nonneg hM_pos.le
  refine mem_convexHull_realEpigraph_of_mem_Icc
    (f := fun y : ℝ ↦ (invOneAddAbs y : EReal)) hx ?_ ?_
  · exact EReal.coe_le_coe_iff.mpr (by simpa [invOneAddAbs, abs_neg, hM_abs] using hsmall.le)
  · exact EReal.coe_le_coe_iff.mpr (by simpa [invOneAddAbs, hM_abs] using hsmall.le)

/-- The convex hull of the closure of the reciprocal epigraph is the open upper half-plane. -/
public theorem convexHull_closure_invOneAddAbsEpigraph :
    convexHull ℝ (closure invOneAddAbsEpigraph) = Set.univ ×ˢ Set.Ioi (0 : ℝ) := by
  rw [isClosed_invOneAddAbsEpigraph.closure_eq]
  apply le_antisymm
  · refine convexHull_min ?_ (convex_univ.prod (convex_Ioi (0 : ℝ)))
    intro p hp
    exact Set.mem_prod.mpr ⟨Set.mem_univ _, snd_pos_of_mem_invOneAddAbsEpigraph p hp⟩
  · -- At each positive height, the epigraph contains two points bracketing the given point.
    intro p hp
    exact mem_convexHull_invOneAddAbsEpigraph_of_mem_upperHalfPlane p hp

/-- The closure of the convex hull of the reciprocal epigraph is the closed upper half-plane. -/
public theorem closure_convexHull_invOneAddAbsEpigraph :
    closure (convexHull ℝ invOneAddAbsEpigraph) = Set.univ ×ˢ Set.Ici (0 : ℝ) := by
  calc
    closure (convexHull ℝ invOneAddAbsEpigraph)
        = closure (convexHull ℝ (closure invOneAddAbsEpigraph)) := by
            rw [isClosed_invOneAddAbsEpigraph.closure_eq]
    _ = closure (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
          rw [convexHull_closure_invOneAddAbsEpigraph]
    _ = Set.univ ×ˢ Set.Ici (0 : ℝ) := by
          rw [closure_prod_eq, closure_univ, closure_Ioi]

/-- For the closed epigraph of `x ↦ 1 / (1 + |x|)`, taking closure before or after the
convex hull gives different sets. -/
public theorem convexHull_closure_ne_closure_convexHull_invOneAddAbsEpigraph :
    convexHull ℝ (closure invOneAddAbsEpigraph) ≠
      closure (convexHull ℝ invOneAddAbsEpigraph) := by
  intro hEq
  -- The origin belongs to the closed upper half-plane and is excluded from the open one.
  have horigin_mem : ((0 : ℝ), (0 : ℝ)) ∈ closure (convexHull ℝ invOneAddAbsEpigraph) := by
    rw [closure_convexHull_invOneAddAbsEpigraph]
    simp
  have horigin_not_mem : ((0 : ℝ), (0 : ℝ)) ∉ convexHull ℝ (closure invOneAddAbsEpigraph) := by
    rw [convexHull_closure_invOneAddAbsEpigraph]
    simp
  exact horigin_not_mem (hEq ▸ horigin_mem)

end ReasLib.Analysis.Convex

@[expose] public section

open scoped BigOperators

/-- The convex hull of an extended-real function takes the infimum of the real heights in
each vertical fiber of the ordinary convex hull of its epigraph. -/
noncomputable def convexHullFunction {n : Nat} (g : (Fin n → Real) → EReal) :
    (Fin n → Real) → EReal :=
  fun x =>
    sInf ((fun μ : ℝ => (μ : EReal)) '' { μ : ℝ |
      (x, μ) ∈
        convexHull Real (epigraph (S := (Set.univ : Set (Fin n → Real))) g) })

/-- The convex hull function is the extended-real infimum of each real-height section
of the convex hull of its epigraph. -/
lemma convexHullFunction_eq_inf_section {n : Nat} (g : (Fin n → Real) → EReal) :
    convexHullFunction g =
      fun x =>
        sInf ((fun μ : ℝ => (μ : EReal)) '' { μ : ℝ |
          (x, μ) ∈ convexHull ℝ (epigraph (S := (Set.univ : Set (Fin n → Real))) g) }) := by
  rfl

/-- The convex hull of an extended-real function is convex on the whole coordinate space. -/
theorem convexFunctionOn_convexHullFunction {n : Nat} (g : (Fin n → Real) → EReal) :
    ConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) (convexHullFunction g) := by
  apply (convexFunctionOn_univ_iff_is_convex_function _).2
  exact is_convex_function_sInf_real_fiber (convex_convexHull ℝ _)

/-- Convex hull of `epi g` lies in `epi h` when `h` is convex and `h ≤ g`. -/
private lemma convexHull_epigraph_subset_of_convex {n : Nat} {h g : (Fin n → Real) → EReal}
    (hh : ConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) h)
    (h_le_g : h ≤ g) :
    convexHull ℝ (epigraph (S := (Set.univ : Set (Fin n → Real))) g) ⊆
      epigraph (S := (Set.univ : Set (Fin n → Real))) h := by
  apply convexHull_min _ (convex_epigraph_of_convexFunctionOn hh)
  simpa only [epigraph_univ_eq_realEpigraph] using
    (realEpigraph_subset_realEpigraph_iff (f := g) (g := h)).mpr h_le_g

/-- If a set lies in the epigraph of a function, the function bounds from below
the extended-real infimum of every vertical section of that set. -/
lemma le_inf_section_of_subset_epigraph {n : Nat} {h : (Fin n → Real) → EReal}
    {F : Set ((Fin n → Real) × Real)}
    (hF : F ⊆ epigraph (S := (Set.univ : Set (Fin n → Real))) h) :
    h ≤ fun x =>
      sInf ((fun μ : ℝ => (μ : EReal)) '' { μ : ℝ | (x, μ) ∈ F }) := by
  intro x
  refine le_sInf ?_
  intro z hz
  rcases hz with ⟨μ, hμ, rfl⟩
  have hxmem :
      (x, μ) ∈ epigraph (S := (Set.univ : Set (Fin n → Real))) h := hF hμ
  exact (mem_epigraph_univ_iff (f := h)).1 hxmem

/-- The convex hull of an extended-real function is its greatest convex minorant. -/
theorem convexHullFunction_greatest_convex_minorant {n : Nat} (g : (Fin n → Real) → EReal) :
    let f := convexHullFunction g;
    ConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f ∧
      f ≤ g ∧
      ∀ h : (Fin n → Real) → EReal,
        ConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) h →
        h ≤ g →
        h ≤ f := by
  refine ⟨convexFunctionOn_convexHullFunction g, ?_, ?_⟩
  · exact le_of_epigraph_subset_inf_section (subset_convexHull ℝ _)
  · intro h hh h_le_g
    exact le_inf_section_of_subset_epigraph (convexHull_epigraph_subset_of_convex hh h_le_g)

/-- A point belongs to the convex hull of a real-height epigraph exactly when it is
a finite convex combination of points whose real heights bound the function values. -/
lemma mem_convexHull_epigraph_iff_fin_combo {n : Nat} {g : (Fin n → Real) → EReal}
    {x : Fin n → Real} {μ : Real} :
    (x, μ) ∈ convexHull ℝ (epigraph (S := (Set.univ : Set (Fin n → Real))) g) ↔
      ∃ (m : Nat) (lam : Fin m → Real) (x' : Fin m → (Fin n → Real))
        (μ' : Fin m → Real),
        (∀ i, 0 ≤ lam i) ∧
        (Finset.univ.sum (fun i => lam i) = 1) ∧
        (Finset.univ.sum (fun i => lam i • x' i) = x) ∧
        (Finset.univ.sum (fun i => lam i * μ' i) = μ) ∧
        (∀ i, g (x' i) ≤ (μ' i : EReal)) := by
  classical
  constructor
  · intro hp
    obtain ⟨ι, _, w, z, hw₀, hw₁, hz, hsum⟩ :=
      (mem_convexHull_iff_exists_fintype (R := ℝ)).mp hp
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    refine ⟨Fintype.card ι, w ∘ e, (fun i => (z (e i)).1), (fun i => (z (e i)).2),
      fun i => hw₀ (e i), ?_, ?_, ?_, fun i => mem_epigraph_univ_iff.mp (hz (e i))⟩
    · exact (Equiv.sum_comp e w).trans hw₁
    · calc
        (∑ i, w (e i) • (z (e i)).1) = ∑ i, w i • (z i).1 :=
          Equiv.sum_comp e (fun i => w i • (z i).1)
        _ = x := by simpa only [Prod.fst_sum, Prod.smul_fst] using congrArg Prod.fst hsum
    · calc
        (∑ i, w (e i) * (z (e i)).2) = ∑ i, w i * (z i).2 :=
          Equiv.sum_comp e (fun i => w i * (z i).2)
        _ = μ := by
          simpa only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hsum
  · rintro ⟨m, lam, x', μ', h₀, h₁, hx, hμ, hle⟩
    apply mem_convexHull_of_exists_fintype lam (fun i => (x' i, μ' i)) h₀ h₁
      (fun i => mem_epigraph_univ_iff.mpr (hle i))
    exact Prod.ext (by simpa only [Prod.fst_sum, Prod.smul_fst] using hx)
      (by simpa only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] using hμ)

/-- If an extended-real function on the real coordinate space never takes the value `⊥`,
its convex hull at `x` is the infimum of the costs of finite convex combinations with
barycenter `x`. Each cost is the sum of the function values weighted by the real coefficients. -/
theorem convexHullFunction_eq_sInf_convexCombination {n : Nat}
    {g : (Fin n → Real) → EReal} (h_not_bot : ∀ x, g x ≠ (⊥ : EReal)) :
    ∀ x : Fin n → Real,
      convexHullFunction g x =
        sInf { z : EReal |
          ∃ (m : Nat) (lam : Fin m → Real) (x' : Fin m → (Fin n → Real)),
            (∀ i, 0 ≤ lam i) ∧
            (Finset.univ.sum (fun i => lam i) = 1) ∧
            (Finset.univ.sum (fun i => lam i • x' i) = x) ∧
            z = Finset.univ.sum (fun i => ((lam i : Real) : EReal) * g (x' i)) } := by
  classical
  intro x
  let A : Set ℝ :=
    { μ : ℝ |
      (x, μ) ∈ convexHull ℝ (epigraph (S := (Set.univ : Set (Fin n → Real))) g) }
  let A' : Set EReal := (fun μ : ℝ => (μ : EReal)) '' A
  let B : Set EReal :=
    { z : EReal |
      ∃ (m : Nat) (lam : Fin m → Real) (x' : Fin m → (Fin n → Real)),
        (∀ i, 0 ≤ lam i) ∧
        (Finset.univ.sum (fun i => lam i) = 1) ∧
        (Finset.univ.sum (fun i => lam i • x' i) = x) ∧
        z = Finset.univ.sum (fun i => ((lam i : Real) : EReal) * g (x' i)) }
  have hle : sInf B ≤ sInf A' := by
    refine le_sInf ?_
    intro z hz
    rcases hz with ⟨μ, hμ, rfl⟩
    rcases
        (mem_convexHull_epigraph_iff_fin_combo (g := g) (x := x) (μ := μ)).1 hμ with
      ⟨m, lam, x', μ', h0, hsum1, hsumx, hsumμ, hleμ⟩
    let b : EReal :=
      Finset.univ.sum (fun i => ((lam i : Real) : EReal) * g (x' i))
    have hbmem : b ∈ B := by
      refine ⟨m, lam, x', h0, hsum1, hsumx, rfl⟩
    have hb : sInf B ≤ b := sInf_le hbmem
    have hsum_le :
        b ≤
          Finset.univ.sum (fun i => ((lam i : Real) : EReal) * (μ' i : EReal)) := by
      simpa [b] using
        (EReal.sum_mul_le_sum_mul_of_nonneg Finset.univ lam
          (fun i => g (x' i)) (fun i => (μ' i : EReal)) (fun i _ => h0 i) (fun i _ => hleμ i))
    have hsumμE :
        Finset.univ.sum (fun i => ((lam i : Real) : EReal) * (μ' i : EReal)) = (μ : EReal) := by
      have hsum' :
          Finset.univ.sum (fun i => ((lam i : Real) : EReal) * (μ' i : EReal)) =
            Finset.univ.sum (fun i => ((lam i * μ' i : Real) : EReal)) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        simp [EReal.coe_mul]
      have hsum'' :
          Finset.univ.sum (fun i => ((lam i * μ' i : Real) : EReal)) =
            ((Finset.univ.sum (fun i => lam i * μ' i) : ℝ) : EReal) := by
        exact ereal_sum_coe Finset.univ (fun i => lam i * μ' i)
      calc
        Finset.univ.sum (fun i => ((lam i : Real) : EReal) * (μ' i : EReal))
            = ((Finset.univ.sum (fun i => lam i * μ' i) : ℝ) : EReal) := by
                exact hsum'.trans hsum''
        _ = (μ : EReal) := by simp [hsumμ]
    exact le_trans hb (by simpa [hsumμE] using hsum_le)
  have hge : sInf A' ≤ sInf B := by
    refine le_sInf ?_
    intro z hz
    rcases hz with ⟨m, lam, x', h0, hsum1, hsumx, rfl⟩
    by_cases hztop :
        (Finset.univ.sum (fun i => ((lam i : Real) : EReal) * g (x' i)) = ⊤)
    · simp [hztop]
    · have hpos_exists : ∃ i, 0 < lam i := by
        by_contra hpos
        have h0' : ∀ i, lam i = 0 := by
          intro i
          have hle : lam i ≤ 0 := le_of_not_gt ((not_exists.mp hpos) i)
          exact le_antisymm hle (h0 i)
        have hsum0 : Finset.univ.sum (fun i => lam i) = 0 := by
          simp [h0']
        exact (one_ne_zero (α := Real)) (hsum1.symm.trans hsum0)
      have hnot_top_pos : ∀ i, 0 < lam i → g (x' i) ≠ ⊤ := by
        intro i hi
        by_contra htop
        have hposE : (0 : EReal) < (lam i : EReal) := (EReal.coe_pos).2 hi
        have hterm_top :
            ((lam i : Real) : EReal) * g (x' i) = ⊤ := by
          simpa [htop] using (EReal.mul_top_of_pos (x := (lam i : EReal)) hposE)
        have hsum_top :
            Finset.univ.sum (fun i => ((lam i : Real) : EReal) * g (x' i)) = ⊤ := by
          have hsum :=
            (Finset.add_sum_erase (s := Finset.univ)
              (f := fun i => ((lam i : Real) : EReal) * g (x' i))
              (a := i) (h := Finset.mem_univ i))
          have hsum_ne_bot :
              (Finset.univ.erase i).sum (fun i => ((lam i : Real) : EReal) * g (x' i)) ≠ ⊥ := by
            refine
              EReal.finset_sum_ne_bot (Finset.univ.erase i)
                (fun i => ((lam i : Real) : EReal) * g (x' i)) ?_
            intro j hj
            have hne_bot : g (x' j) ≠ ⊥ := h_not_bot (x' j)
            refine (EReal.mul_ne_bot ((lam j : Real) : EReal) (g (x' j))).2 ?_
            refine ⟨?_, ?_, ?_, ?_⟩
            · left
              exact EReal.coe_ne_bot _
            · right
              exact hne_bot
            · left
              exact EReal.coe_ne_top _
            · left
              exact (EReal.coe_nonneg).2 (h0 j)
          calc
            Finset.univ.sum (fun i => ((lam i : Real) : EReal) * g (x' i))
                = ((lam i : Real) : EReal) * g (x' i) +
                    (Finset.univ.erase i).sum (fun i =>
                      ((lam i : Real) : EReal) * g (x' i)) := by
                  simpa using hsum.symm
            _ = ⊤ := by
                  simpa [hterm_top] using (EReal.top_add_of_ne_bot hsum_ne_bot)
        exact hztop hsum_top
      obtain ⟨i0, hi0pos⟩ := hpos_exists
      have hi0top : g (x' i0) ≠ ⊤ := hnot_top_pos i0 hi0pos
      let x'' : Fin m → (Fin n → Real) :=
        fun i => if lam i = 0 then x' i0 else x' i
      have hsumx' :
          Finset.univ.sum (fun i => lam i • x'' i) = x := by
        have hsum_eq :
            Finset.univ.sum (fun i => lam i • x'' i) =
              Finset.univ.sum (fun i => lam i • x' i) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          by_cases hli : lam i = 0
          · simp [x'', hli]
          · simp [x'', hli]
        simpa [hsum_eq] using hsumx
      have hnot_top : ∀ i, g (x'' i) ≠ ⊤ := by
        intro i
        by_cases hli : lam i = 0
        · simp [x'', hli, hi0top]
        · have hpos : 0 < lam i := lt_of_le_of_ne (h0 i) (Ne.symm hli)
          have hnot : g (x' i) ≠ ⊤ := hnot_top_pos i hpos
          simp [x'', hli, hnot]
      let μ' : Fin m → Real := fun i => (g (x'' i)).toReal
      have hleμ' : ∀ i, g (x'' i) ≤ (μ' i : EReal) := by
        intro i
        have htop : g (x'' i) ≠ ⊤ := hnot_top i
        have hbot : g (x'' i) ≠ ⊥ := h_not_bot (x'' i)
        have hcoe : ((g (x'' i)).toReal : EReal) = g (x'' i) :=
          EReal.coe_toReal htop hbot
        simp [μ', hcoe]
      let μ : Real := Finset.univ.sum (fun i => lam i * μ' i)
      have hmem :
          (x, μ) ∈ convexHull ℝ (epigraph (S := (Set.univ : Set (Fin n → Real))) g) := by
        refine (mem_convexHull_epigraph_iff_fin_combo (g := g) (x := x) (μ := μ)).2 ?_
        refine ⟨m, lam, x'', μ', h0, hsum1, hsumx', rfl, hleμ'⟩
      have hmem' : (μ : EReal) ∈ A' := by
        refine ⟨μ, ?_, rfl⟩
        simpa [A] using hmem
      have hleA : sInf A' ≤ (μ : EReal) := sInf_le hmem'
      have hsum_x'' :
          Finset.univ.sum (fun i => ((lam i : Real) : EReal) * g (x'' i)) =
            Finset.univ.sum (fun i => ((lam i : Real) : EReal) * g (x' i)) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        by_cases hli : lam i = 0
        · simp [x'', hli]
        · simp [x'', hli]
      have hsum_toReal :
          Finset.univ.sum (fun i => ((lam i : Real) : EReal) * g (x'' i)) = (μ : EReal) := by
        have hsum' :
            Finset.univ.sum (fun i => ((lam i : Real) : EReal) * g (x'' i)) =
              Finset.univ.sum (fun i => ((lam i * μ' i : Real) : EReal)) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          have htop : g (x'' i) ≠ ⊤ := hnot_top i
          have hbot : g (x'' i) ≠ ⊥ := h_not_bot (x'' i)
          have hcoe :
              (μ' i : EReal) = g (x'' i) := by
            simpa [μ'] using (EReal.coe_toReal htop hbot)
          calc
            ((lam i : Real) : EReal) * g (x'' i)
                = ((lam i : Real) : EReal) * (μ' i : EReal) := by
                    simp [hcoe]
            _ = ((lam i * μ' i : Real) : EReal) := by simp [EReal.coe_mul]
        have hsum'' :
            Finset.univ.sum (fun i => ((lam i * μ' i : Real) : EReal)) =
              ((Finset.univ.sum (fun i => lam i * μ' i) : ℝ) : EReal) := by
          exact ereal_sum_coe Finset.univ (fun i => lam i * μ' i)
        have hsumμ : ((Finset.univ.sum (fun i => lam i * μ' i) : ℝ) : EReal) = (μ : EReal) := by
          rfl
        calc
          Finset.univ.sum (fun i => ((lam i : Real) : EReal) * g (x'' i))
              = ((Finset.univ.sum (fun i => lam i * μ' i) : ℝ) : EReal) := by
                  exact hsum'.trans hsum''
          _ = (μ : EReal) := hsumμ
      have hz_eq :
          (μ : EReal) =
            Finset.univ.sum (fun i => ((lam i : Real) : EReal) * g (x' i)) := by
        exact hsum_toReal.symm.trans hsum_x''
      simpa [hz_eq] using hleA
  have hEq : sInf A' = sInf B := le_antisymm hge hle
  simpa [convexHullFunction_eq_inf_section, A, A', B] using hEq

/-- The convex hull of an arbitrary indexed family of extended-real functions takes the
extended-real infimum of the real heights in each vertical fiber of the ordinary convex
hull of the union of their epigraphs. -/
noncomputable def convexHullFunctionFamily {n : Nat} {ι : Sort _}
    (f : ι → (Fin n → Real) → EReal) : (Fin n → Real) → EReal :=
  fun x =>
    sInf ((fun μ : ℝ => (μ : EReal)) '' { μ : ℝ |
      (x, μ) ∈
        convexHull ℝ (⋃ i, epigraph (S := (Set.univ : Set (Fin n → Real))) (f i)) })

/-- Each epigraph sits inside the convex hull of the union of epigraphs. -/
lemma epigraph_subset_convexHull_union {n : Nat} {ι : Sort _}
    (f : ι → (Fin n → Real) → EReal) (i : ι) :
    epigraph (S := (Set.univ : Set (Fin n → Real))) (f i) ⊆
      convexHull ℝ (⋃ i, epigraph (S := (Set.univ : Set (Fin n → Real))) (f i)) := by
  intro p hp
  have hsubset :
      (⋃ i, epigraph (S := (Set.univ : Set (Fin n → Real))) (f i)) ⊆
        convexHull ℝ (⋃ i, epigraph (S := (Set.univ : Set (Fin n → Real))) (f i)) := by
    simpa using
      (subset_convexHull (𝕜 := ℝ)
        (s := ⋃ i, epigraph (S := (Set.univ : Set (Fin n → Real))) (f i)))
  exact hsubset (Set.mem_iUnion.mpr ⟨i, hp⟩)

/-- If a convex function lies below each member, then the convex hull of the union of
their epigraphs lies in its epigraph. -/
lemma convexHull_union_subset_epigraph_of_le {n : Nat} {ι : Sort _}
    {f : ι → (Fin n → Real) → EReal} {h : (Fin n → Real) → EReal}
    (hh : ConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) h)
    (h_le_f : ∀ i, h ≤ f i) :
    convexHull ℝ (⋃ i, epigraph (S := (Set.univ : Set (Fin n → Real))) (f i)) ⊆
      epigraph (S := (Set.univ : Set (Fin n → Real))) h := by
  have hsubset :
      (⋃ i, epigraph (S := (Set.univ : Set (Fin n → Real))) (f i)) ⊆
        epigraph (S := (Set.univ : Set (Fin n → Real))) h := by
    intro p hp
    rcases Set.mem_iUnion.1 hp with ⟨i, hi⟩
    have hsubset_i :
        epigraph (S := (Set.univ : Set (Fin n → Real))) (f i) ⊆
          epigraph (S := (Set.univ : Set (Fin n → Real))) h :=
      by
        simpa only [epigraph_univ_eq_realEpigraph] using
          (realEpigraph_subset_realEpigraph_iff (f := f i) (g := h)).mpr (h_le_f i)
    exact hsubset_i hi
  have hconv :
      Convex ℝ (epigraph (S := (Set.univ : Set (Fin n → Real))) h) :=
    convex_epigraph_of_convexFunctionOn (f := h) hh
  exact convexHull_min hsubset hconv

/-- Membership in the convex hull of a union of epigraphs gives a finite convex combination
of epigraph points with explicit indices. -/
lemma mem_convexHull_union_epigraph_iff_fin_combo {n : Nat} {ι : Sort _}
    {f : ι → (Fin n → Real) → EReal} {x : Fin n → Real} {μ : Real} :
    (x, μ) ∈
        convexHull ℝ (⋃ i, epigraph (S := (Set.univ : Set (Fin n → Real))) (f i)) ↔
      ∃ (m : Nat) (idx : Fin m → ι) (lam : Fin m → Real) (x' : Fin m → (Fin n → Real))
        (μ' : Fin m → Real),
        (∀ i, 0 ≤ lam i) ∧
        (Finset.univ.sum (fun i => lam i) = 1) ∧
        (Finset.univ.sum (fun i => lam i • x' i) = x) ∧
        (Finset.univ.sum (fun i => lam i * μ' i) = μ) ∧
        (∀ i, f (idx i) (x' i) ≤ (μ' i : EReal)) := by
  classical
  constructor
  · intro hx
    rcases
        (mem_convexHull_iff_exists_fintype (R := Real)
            (s := ⋃ i, epigraph (S := (Set.univ : Set (Fin n → Real))) (f i))
            (x := (x, μ))).1 hx with
      ⟨ι0, _inst, w, z, hw0, hw1, hz, hsum⟩
    let e : ι0 ≃ Fin (Fintype.card ι0) := Fintype.equivFin ι0
    refine
      ⟨Fintype.card ι0,
        (fun i => Classical.choose (Set.mem_iUnion.1 (hz (e.symm i)))),
        (fun i => w (e.symm i)),
        (fun i => (z (e.symm i)).1),
        (fun i => (z (e.symm i)).2),
        ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      exact hw0 (e.symm i)
    · have hsum' : (∑ i, w (e.symm i)) = ∑ i, w i := by
        simpa using (Equiv.sum_comp e.symm (fun i => w i))
      simpa [hsum'] using hw1
    · have hsum_fst : (∑ i, w i • (z i).1) = x := by
        have h := congrArg Prod.fst hsum
        have h' :
            Finset.univ.sum (fun i => (w i • z i).1) = x := by
          simpa only [Prod.fst_sum] using h
        simpa using h'
      have hsum' :
          (∑ i, w (e.symm i) • (z (e.symm i)).1) = ∑ i, w i • (z i).1 := by
        simpa using (Equiv.sum_comp e.symm (fun i => w i • (z i).1))
      simpa [hsum'] using hsum_fst
    · have hsum_snd : (∑ i, w i • (z i).2) = μ := by
        have h := congrArg Prod.snd hsum
        have h' :
            Finset.univ.sum (fun i => (w i • z i).2) = μ := by
          simpa only [Prod.snd_sum] using h
        simpa [smul_eq_mul] using h'
      have hsum' :
          (∑ i, w (e.symm i) * (z (e.symm i)).2) = ∑ i, w i * (z i).2 := by
        simpa using (Equiv.sum_comp e.symm (fun i => w i • (z i).2))
      have hsum_snd' : (∑ i, w i * (z i).2) = μ := by
        simpa [smul_eq_mul] using hsum_snd
      simpa [hsum'] using hsum_snd'
    · intro i
      have hz' :
          z (e.symm i) ∈
            epigraph (S := (Set.univ : Set (Fin n → Real)))
              (f (Classical.choose (Set.mem_iUnion.1 (hz (e.symm i))))) := by
        have h := Classical.choose_spec (Set.mem_iUnion.1 (hz (e.symm i)))
        simpa using h
      exact (mem_epigraph_univ_iff (f := f
        (Classical.choose (Set.mem_iUnion.1 (hz (e.symm i)))))).1 hz'
  · rintro ⟨m, idx, lam, x', μ', h0, hsum1, hsumx, hsumμ, hle⟩
    refine
      mem_convexHull_of_exists_fintype
        (s := ⋃ i, epigraph (S := (Set.univ : Set (Fin n → Real))) (f i))
        (x := (x, μ)) (w := lam) (z := fun i => (x' i, μ' i)) ?_ ?_ ?_ ?_
    · intro i
      exact h0 i
    · simpa using hsum1
    · intro i
      exact Set.mem_iUnion.2 ⟨idx i,
        (mem_epigraph_univ_iff (f := f (idx i))).2 (hle i)⟩
    · apply Prod.ext
      · have hsum_fst :
          (Finset.univ.sum (fun i => (lam i • x' i, lam i * μ' i))).1 =
            Finset.univ.sum (fun i => lam i • x' i) := by
          simp only [Prod.fst_sum]
        simpa [hsum_fst] using hsumx
      · have hsum_snd :
          (Finset.univ.sum (fun i => (lam i • x' i, lam i * μ' i))).2 =
            Finset.univ.sum (fun i => lam i * μ' i) := by
          simp only [Prod.snd_sum]
        have hsumμ' : Finset.univ.sum (fun i => lam i * μ' i) = μ := by
          simpa [smul_eq_mul] using hsumμ
        simp [hsum_snd, hsumμ']

/-- For proper convex members, a `Fin`-indexed convex combination of epigraph points can
be grouped over a `Finset` of labels. Grouping preserves the barycenter and height
and supplies an epigraph point even at labels with zero weight. -/
lemma merge_epigraph_combo_finset {n : Nat} {ι : Sort _}
    {f : ι → (Fin n → Real) → EReal}
    (hf : ∀ i, ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) (f i))
    {m : Nat} {idx : Fin m → ι} {lam : Fin m → Real}
    {x' : Fin m → (Fin n → Real)} {μ' : Fin m → Real} {x : Fin n → Real} {μ : Real}
    (h0 : ∀ i, 0 ≤ lam i)
    (hsum1 : Finset.univ.sum (fun i => lam i) = 1)
    (hsumx : Finset.univ.sum (fun i => lam i • x' i) = x)
    (hsumμ : Finset.univ.sum (fun i => lam i * μ' i) = μ)
    (hle : ∀ i, f (idx i) (x' i) ≤ (μ' i : EReal)) :
    ∃ (s : Finset ι) (lam' : ι → Real) (x'' : ι → (Fin n → Real)) (μ'' : ι → Real),
      (∀ i, 0 ≤ lam' i) ∧
      (∀ i, i ∉ s → lam' i = 0) ∧
      (s.sum (fun i => lam' i) = 1) ∧
      (s.sum (fun i => lam' i • x'' i) = x) ∧
      (s.sum (fun i => lam' i * μ'' i) = μ) ∧
      (∀ i, f i (x'' i) ≤ (μ'' i : EReal)) := by
  classical
  let s : Finset ι := Finset.univ.image idx
  have hne :
      ∀ i, Set.Nonempty
        (epigraph (S := (Set.univ : Set (Fin n → Real))) (f i)) := fun i => (hf i).2.1
  let x0 : ι → (Fin n → Real) := fun i => (Classical.choose (hne i)).1
  let μ0 : ι → Real := fun i => (Classical.choose (hne i)).2
  have hx0 : ∀ i, f i (x0 i) ≤ (μ0 i : EReal) := by
    intro i
    have hmem := Classical.choose_spec (hne i)
    exact (mem_epigraph_univ_iff (f := f i)).1 hmem
  let fiber : ι → Finset (Fin m) := fun i => Finset.univ.filter (fun j => idx j = i)
  let lam' : ι → Real := fun i => (fiber i).sum (fun j => lam j)
  let x'' : ι → (Fin n → Real) := fun i =>
    if h : lam' i = 0 then x0 i
    else (fiber i).sum (fun j => (lam j / lam' i) • x' j)
  let μ'' : ι → Real := fun i =>
    if h : lam' i = 0 then μ0 i
    else (fiber i).sum (fun j => (lam j / lam' i) * μ' j)
  have hlam'_nonneg : ∀ i, 0 ≤ lam' i := by
    intro i
    refine Finset.sum_nonneg ?_
    intro j hj
    exact h0 j
  have hzero_fiber : ∀ i, lam' i = 0 → ∀ j ∈ fiber i, lam j = 0 := by
    intro i hli j hj
    have hsum_zero : (fiber i).sum (fun k => lam k) = 0 := by
      simpa [lam'] using hli
    have hnonneg : ∀ k ∈ fiber i, 0 ≤ lam k := by
      intro k hk
      exact h0 k
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum_zero
    exact hzero j hj
  have hsupport : ∀ i, i ∉ s → lam' i = 0 := by
    intro i hi
    have hnone : ∀ j : Fin m, idx j ≠ i := by
      intro j hji
      have hmem : idx j ∈ s := by
        refine Finset.mem_image_of_mem idx ?_
        simp
      have : i ∈ s := by
        simpa [hji] using hmem
      exact hi this
    have hfilter : fiber i = ∅ := by
      ext j
      simp [fiber, hnone j]
    simp [lam', hfilter]
  have hmulx : ∀ i, lam' i • x'' i = (fiber i).sum (fun j => lam j • x' j) := by
    intro i
    by_cases hli : lam' i = 0
    · have hsum_zero : (fiber i).sum (fun j => lam j • x' j) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro j hj
        simp [hzero_fiber i hli j hj]
      simp [x'', hli, hsum_zero]
    · calc
        lam' i • x'' i
            = lam' i • (fiber i).sum (fun j => (lam j / lam' i) • x' j) := by
                simp [x'', hli]
        _ = (fiber i).sum (fun j => lam' i • ((lam j / lam' i) • x' j)) := by
              simpa using (Finset.smul_sum (s := fiber i)
                (f := fun j => (lam j / lam' i) • x' j) (r := lam' i))
        _ = (fiber i).sum (fun j => (lam' i * (lam j / lam' i)) • x' j) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              simp [smul_smul]
        _ = (fiber i).sum (fun j => lam j • x' j) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              have hmul : lam' i * (lam j / lam' i) = lam j := by
                field_simp [hli]
              simp [hmul]
  have hmulμ : ∀ i, lam' i * μ'' i = (fiber i).sum (fun j => lam j * μ' j) := by
    intro i
    by_cases hli : lam' i = 0
    · have hsum_zero : (fiber i).sum (fun j => lam j * μ' j) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro j hj
        simp [hzero_fiber i hli j hj]
      simp [μ'', hli, hsum_zero]
    · calc
        lam' i * μ'' i
            = lam' i * (fiber i).sum (fun j => (lam j / lam' i) * μ' j) := by
                simp [μ'', hli]
        _ = (fiber i).sum (fun j => lam' i * ((lam j / lam' i) * μ' j)) := by
              simpa using (Finset.mul_sum (s := fiber i)
                (f := fun j => (lam j / lam' i) * μ' j) (a := lam' i))
        _ = (fiber i).sum (fun j => lam j * μ' j) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              have hmul : lam' i * (lam j / lam' i) = lam j := by
                field_simp [hli]
              calc
                lam' i * ((lam j / lam' i) * μ' j) =
                    (lam' i * (lam j / lam' i)) * μ' j := by ring
                _ = lam j * μ' j := by simp [hmul]
  have hmaps :
      ∀ j ∈ (Finset.univ : Finset (Fin m)), idx j ∈ s := by
    intro j hj
    exact Finset.mem_image_of_mem idx hj
  have hsum_lam' :
      s.sum (fun i => lam' i) = Finset.univ.sum (fun j => lam j) := by
    have hsum :=
      Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin m)))
        (t := s) (g := idx) (f := lam) hmaps
    simpa [lam', fiber] using hsum
  have hsum1' : s.sum (fun i => lam' i) = 1 := by
    simpa [hsum1] using hsum_lam'
  have hsumx' : s.sum (fun i => lam' i • x'' i) = x := by
    have hsum :=
      Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin m)))
        (t := s) (g := idx) (f := fun j => lam j • x' j) hmaps
    have hsum' :
        s.sum (fun i => (fiber i).sum (fun j => lam j • x' j)) =
          Finset.univ.sum (fun j => lam j • x' j) := by
      simpa [fiber] using hsum
    have hsum'' :
        s.sum (fun i => lam' i • x'' i) =
          s.sum (fun i => (fiber i).sum (fun j => lam j • x' j)) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      exact hmulx i
    calc
      s.sum (fun i => lam' i • x'' i) =
          Finset.univ.sum (fun j => lam j • x' j) := by
            exact hsum''.trans hsum'
      _ = x := hsumx
  have hsumμ' : s.sum (fun i => lam' i * μ'' i) = μ := by
    have hsum :=
      Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin m)))
        (t := s) (g := idx) (f := fun j => lam j * μ' j) hmaps
    have hsum' :
        s.sum (fun i => (fiber i).sum (fun j => lam j * μ' j)) =
          Finset.univ.sum (fun j => lam j * μ' j) := by
      simpa [fiber] using hsum
    have hsum'' :
        s.sum (fun i => lam' i * μ'' i) =
          s.sum (fun i => (fiber i).sum (fun j => lam j * μ' j)) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      exact hmulμ i
    calc
      s.sum (fun i => lam' i * μ'' i) =
          Finset.univ.sum (fun j => lam j * μ' j) := by
            exact hsum''.trans hsum'
      _ = μ := hsumμ
  have hle' : ∀ i, f i (x'' i) ≤ (μ'' i : EReal) := by
    intro i
    by_cases hli : lam' i = 0
    · simpa [x'', μ'', hli] using hx0 i
    · have hconv :
          Convex ℝ
            (epigraph (S := (Set.univ : Set (Fin n → Real))) (f i)) :=
        convex_epigraph_of_convexFunctionOn (f := f i) (hf i).1
      have hnonneg : ∀ j ∈ fiber i, 0 ≤ lam j / lam' i := by
        intro j hj
        have hpos : 0 < lam' i := lt_of_le_of_ne (hlam'_nonneg i) (Ne.symm hli)
        exact div_nonneg (h0 j) (le_of_lt hpos)
      have hsum_w : (fiber i).sum (fun j => lam j / lam' i) = 1 := by
        have hsum_div := (Finset.sum_div (s := fiber i) (f := lam) (a := lam' i)).symm
        calc
          (fiber i).sum (fun j => lam j / lam' i) =
              ((fiber i).sum (fun j => lam j)) / lam' i := by
                simpa using hsum_div
          _ = lam' i / lam' i := by simp [lam']
          _ = 1 := by field_simp [hli]
      have hmem :
          ∀ j ∈ fiber i,
            (x' j, μ' j) ∈
              epigraph (S := (Set.univ : Set (Fin n → Real))) (f i) := by
        intro j hj
        have hidx : idx j = i := (Finset.mem_filter.1 hj).2
        have hle' : f i (x' j) ≤ (μ' j : EReal) := by
          simpa [hidx] using hle j
        exact (mem_epigraph_univ_iff (f := f i)).2 hle'
      have hcomb' :
          (fiber i).sum (fun j => (lam j / lam' i) • (x' j, μ' j)) ∈
            epigraph (S := (Set.univ : Set (Fin n → Real))) (f i) :=
        hconv.sum_mem hnonneg hsum_w hmem
      have hcomb :
          (fiber i).sum (fun j => ((lam j / lam' i) • x' j, (lam j / lam' i) * μ' j)) ∈
            epigraph (S := (Set.univ : Set (Fin n → Real))) (f i) := by
        simpa [smul_eq_mul] using hcomb'
      have hpair' :
          (fiber i).sum (fun j => ((lam j / lam' i) • x' j, (lam j / lam' i) * μ' j)) =
            ((fiber i).sum (fun j => (lam j / lam' i) • x' j),
              (fiber i).sum (fun j => (lam j / lam' i) * μ' j)) := by
        apply Prod.ext
        · simp only [Prod.fst_sum]
        · simp only [Prod.snd_sum]
      have hpair :
          (fiber i).sum (fun j => ((lam j / lam' i) • x' j, (lam j / lam' i) * μ' j)) =
            (x'' i, μ'' i) := by
        simpa [x'', μ'', hli] using hpair'
      have hmem' :
          (x'' i, μ'' i) ∈
            epigraph (S := (Set.univ : Set (Fin n → Real))) (f i) := by
        simpa [hpair] using hcomb
      exact (mem_epigraph_univ_iff (f := f i)).1 hmem'
  refine ⟨s, lam', x'', μ'', hlam'_nonneg, hsupport, hsum1', hsumx', hsumμ', hle'⟩

/-- Finset-indexed convex combinations give points in the convex hull of the union of epigraphs. -/
lemma mem_convexHull_union_epigraph_of_finset_combo {n : Nat} {ι : Sort _}
    {f : ι → (Fin n → Real) → EReal} {x : Fin n → Real} {s : Finset ι}
    {lam : ι → Real} {x' : ι → (Fin n → Real)} {μ' : ι → Real}
    (h0 : ∀ i, 0 ≤ lam i)
    (hsum1 : s.sum (fun i => lam i) = 1)
    (hsumx : s.sum (fun i => lam i • x' i) = x)
    (hle : ∀ i, f i (x' i) ≤ (μ' i : EReal)) :
    (x, s.sum (fun i => lam i * μ' i)) ∈
      convexHull ℝ (⋃ i, epigraph (S := (Set.univ : Set (Fin n → Real))) (f i)) := by
  classical
  refine
    mem_convexHull_of_exists_fintype
      (s := ⋃ i, epigraph (S := (Set.univ : Set (Fin n → Real))) (f i))
      (x := (x, s.sum (fun i => lam i * μ' i)))
      (w := fun i : {i // i ∈ s} => lam i.1)
      (z := fun i : {i // i ∈ s} => (x' i.1, μ' i.1)) ?_ ?_ ?_ ?_
  · intro i
    exact h0 i.1
  · have hsum1' :
        (Finset.univ.sum (fun i : {i // i ∈ s} => lam i.1)) = 1 := by
        calc
          (Finset.univ.sum (fun i : {i // i ∈ s} => lam i.1)) =
              s.sum (fun i => lam i) := by
                simpa [Finset.univ_eq_attach] using
                  (Finset.sum_attach (s := s) (f := fun i => lam i))
          _ = 1 := hsum1
    exact hsum1'
  · intro i
    exact Set.mem_iUnion.2 ⟨i.1,
      (mem_epigraph_univ_iff (f := f i.1)).2 (hle i.1)⟩
  · apply Prod.ext
    · have hsumx' :
          (s.attach.sum (fun i => lam i.1 • x' i.1)) = x := by
          calc
            s.attach.sum (fun i => lam i.1 • x' i.1) =
                s.sum (fun i => lam i • x' i) := by
                  simpa using (Finset.sum_attach (s := s) (f := fun i => lam i • x' i))
            _ = x := hsumx
      have hsum_fst :
          (s.attach.sum (fun i => (lam i.1 • x' i.1, lam i.1 * μ' i.1))).1 =
            s.attach.sum (fun i => lam i.1 • x' i.1) := by
          simp only [Prod.fst_sum]
      have :
          (s.attach.sum (fun i => (lam i.1 • x' i.1, lam i.1 * μ' i.1))).1 = x := by
        calc
          (s.attach.sum (fun i => (lam i.1 • x' i.1, lam i.1 * μ' i.1))).1 =
              s.attach.sum (fun i => lam i.1 • x' i.1) := hsum_fst
          _ = x := hsumx'
      exact this
    · have hsumμ' :
          s.attach.sum (fun i => lam i.1 * μ' i.1) =
            s.sum (fun i => lam i * μ' i) := by
          simpa using (Finset.sum_attach (s := s) (f := fun i => lam i * μ' i))
      have hsum_snd :
          (s.attach.sum (fun i => (lam i.1 • x' i.1, lam i.1 * μ' i.1))).2 =
            s.attach.sum (fun i => lam i.1 * μ' i.1) := by
          simp only [Prod.snd_sum]
      have :
          (s.attach.sum (fun i => (lam i.1 • x' i.1, lam i.1 * μ' i.1))).2 =
            s.sum (fun i => lam i * μ' i) := by
        calc
          (s.attach.sum (fun i => (lam i.1 • x' i.1, lam i.1 * μ' i.1))).2 =
              s.attach.sum (fun i => lam i.1 * μ' i.1) := hsum_snd
          _ = s.sum (fun i => lam i * μ' i) := hsumμ'
      exact this

/-- The convex-hull function family is the `EReal` inf-section for the convex hull of the
union of epigraphs. -/
lemma convexHullFunctionFamily_eq_inf_section_ereal {n : Nat} {ι : Sort _}
    (f : ι → (Fin n → Real) → EReal) :
    convexHullFunctionFamily f =
      fun x =>
        sInf ((fun μ : ℝ => (μ : EReal)) '' { μ : ℝ |
          (x, μ) ∈
            convexHull ℝ (⋃ i, epigraph (S := (Set.univ : Set (Fin n → Real))) (f i)) }) := by
  rfl

/-- The convex hull of an arbitrary family of extended-real functions is convex on the whole
coordinate space, lies below each member, and dominates every convex common minorant. -/
theorem convexHullFunctionFamily_greatest_convex_minorant {n : Nat} {ι : Sort _}
    (f : ι → (Fin n → Real) → EReal) :
    let g := convexHullFunctionFamily f;
    ConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) g ∧
      (∀ i, g ≤ f i) ∧
      ∀ h : (Fin n → Real) → EReal,
        ConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) h →
        (∀ i, h ≤ f i) →
        h ≤ g := by
  classical
  set g := convexHullFunctionFamily f
  set F :
      Set ((Fin n → Real) × Real) :=
    convexHull ℝ (⋃ i, epigraph (S := (Set.univ : Set (Fin n → Real))) (f i))
  let g' : (Fin n → Real) → EReal :=
    fun x => sInf ((fun μ : ℝ => (μ : EReal)) '' { μ : ℝ | (x, μ) ∈ F })
  have hEq : g = g' := by
    have hEq' := convexHullFunctionFamily_eq_inf_section_ereal (f := f)
    simpa [g, g', F] using hEq'
  have hconv' :
      ConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) g' := by
    apply (convexFunctionOn_univ_iff_is_convex_function g').mpr
    exact is_convex_function_sInf_real_fiber (convex_convexHull ℝ _)
  have hle' : ∀ i, g' ≤ f i := by
    intro i
    have hsubset :
        epigraph (S := (Set.univ : Set (Fin n → Real))) (f i) ⊆ F := by
      simpa [F] using (epigraph_subset_convexHull_union (f := f) i)
    have hle :
        g' ≤ f i :=
      le_of_epigraph_subset_inf_section (h := f i) (F := F) hsubset
    simpa [g', F] using hle
  have hgreat' :
      ∀ h : (Fin n → Real) → EReal,
        ConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) h →
        (∀ i, h ≤ f i) →
        h ≤ g' := by
    intro h hh h_le
    have hsubset :
        F ⊆ epigraph (S := (Set.univ : Set (Fin n → Real))) h := by
      simpa [F] using
        (convexHull_union_subset_epigraph_of_le (f := f) (h := h) hh h_le)
    have hle :
        h ≤ g' :=
      le_inf_section_of_subset_epigraph (h := h) (F := F) hsubset
    simpa [g', F] using hle
  refine And.intro ?_ ?_
  · simpa [g, hEq] using hconv'
  refine And.intro ?_ ?_
  · intro i
    simpa [g, hEq] using hle' i
  · intro h hh h_le
    have hle : h ≤ g' := hgreat' h hh h_le
    simpa [g, hEq] using hle

/-- If some family member has value different from `⊤` at `x`, then the fiber over `x`
in the convex hull of the union of epigraphs is nonempty. -/
lemma fiber_nonempty_convexHull_union_of_exists_ne_top {n : Nat} {ι : Sort _}
    (f : ι → (Fin n → Real) → EReal) {x : Fin n → Real}
    (h : ∃ i, f i x ≠ ⊤) :
    Set.Nonempty
      { μ : ℝ |
        (x, μ) ∈
          convexHull ℝ (⋃ i, epigraph (S := (Set.univ : Set (Fin n → Real))) (f i)) } := by
  classical
  rcases h with ⟨i, htop⟩
  refine ⟨(f i x).toReal, ?_⟩
  have hmem :
      (x, (f i x).toReal) ∈
        epigraph (S := (Set.univ : Set (Fin n → Real))) (f i) := by
    exact (mem_epigraph_univ_iff (f := f i)).2 (EReal.le_coe_toReal htop)
  have hsubset :
      epigraph (S := (Set.univ : Set (Fin n → Real))) (f i) ⊆
        convexHull ℝ (⋃ i, epigraph (S := (Set.univ : Set (Fin n → Real))) (f i)) := by
    simpa using (epigraph_subset_convexHull_union (f := f) i)
  exact hsubset hmem

/-- For each `x`, either the hull has a nonempty fiber over `x`,
or all values are `⊤`. -/
lemma fiber_nonempty_convexHull_union_or_all_top {n : Nat} {ι : Sort _}
    (f : ι → (Fin n → Real) → EReal) (x : Fin n → Real) :
    Set.Nonempty
        { μ : ℝ |
          (x, μ) ∈
            convexHull ℝ (⋃ i, epigraph (S := (Set.univ : Set (Fin n → Real))) (f i)) }
      ∨ (∀ i, f i x = ⊤) := by
  classical
  by_cases h : ∃ i, f i x ≠ ⊤
  · left
    simpa using
      (fiber_nonempty_convexHull_union_of_exists_ne_top (f := f) (x := x) h)
  · right
    intro i
    by_contra hne
    exact h ⟨i, hne⟩

/-- If some member takes the value `⊥` at `x`, then the fiber is unbounded below. -/
lemma not_bddBelow_fiber_convexHull_union_of_exists_bot {n : Nat} {ι : Sort _}
    (f : ι → (Fin n → Real) → EReal) {x : Fin n → Real}
    (h : ∃ i, f i x = ⊥) :
    ¬ BddBelow
        { μ : ℝ |
          (x, μ) ∈
            convexHull ℝ (⋃ i, epigraph (S := (Set.univ : Set (Fin n → Real))) (f i)) } := by
  classical
  rcases h with ⟨i, hi⟩
  have hsubset :
      epigraph (S := (Set.univ : Set (Fin n → Real))) (f i) ⊆
        convexHull ℝ (⋃ i, epigraph (S := (Set.univ : Set (Fin n → Real))) (f i)) := by
    simpa using (epigraph_subset_convexHull_union (f := f) i)
  have hmem :
      ∀ μ : ℝ,
        (x, μ) ∈
          convexHull ℝ (⋃ i, epigraph (S := (Set.univ : Set (Fin n → Real))) (f i)) := by
    intro μ
    have hμ : (x, μ) ∈ epigraph (S := (Set.univ : Set (Fin n → Real))) (f i) := by
      have : f i x ≤ (μ : EReal) := by
        simp [hi]
      exact (mem_epigraph_univ_iff (f := f i)).2 this
    exact hsubset hμ
  have huniv :
      (Set.univ : Set ℝ) ⊆
        { μ : ℝ |
          (x, μ) ∈
            convexHull ℝ (⋃ i, epigraph (S := (Set.univ : Set (Fin n → Real))) (f i)) } := by
    intro μ hμ
    simpa using hmem μ
  intro hbdd
  have hbdd_univ : BddBelow (Set.univ : Set ℝ) := hbdd.mono huniv
  exact (not_bddBelow_univ (α := ℝ)) hbdd_univ

private lemma exists_domain_convexCombination_cost_le_of_mem_convexHull_union_epigraph
    {n : Nat} {ι : Sort _} {f : ι → (Fin n → Real) → EReal}
    (hf : ∀ i, ProperConvexFunctionOn Set.univ (f i))
    {x : Fin n → Real} {μ : Real}
    (hμ : (x, μ) ∈ convexHull ℝ (⋃ i, epigraph Set.univ (f i))) :
    ∃ (s : Finset ι) (lam : ι → Real) (x' : ι → (Fin n → Real)),
      (∀ i, 0 ≤ lam i) ∧
      (∀ i, i ∉ s → lam i = 0) ∧
      (s.sum (fun i => lam i) = 1) ∧
      (s.sum (fun i => lam i • x' i) = x) ∧
      (∀ i, x' i ∈ effectiveDomain Set.univ (f i)) ∧
      s.sum (fun i => ((lam i : Real) : EReal) * f i (x' i)) ≤ (μ : EReal) := by
  classical
  rcases
      (mem_convexHull_union_epigraph_iff_fin_combo (f := f) (x := x) (μ := μ)).1 hμ with
    ⟨m, idx, lam, x', μ', h0, hsum1, hsumx, hsumμ, hleμ⟩
  rcases
      merge_epigraph_combo_finset (f := f) (hf := hf) (idx := idx) (lam := lam) (x' := x')
        (μ' := μ') (x := x) (μ := μ) h0 hsum1 hsumx hsumμ hleμ with
    ⟨s, lam', x'', μ'', h0', hzero', hsum1', hsumx', hsumμ', hle'⟩
  let b : EReal := s.sum (fun i => ((lam' i : Real) : EReal) * f i (x'' i))
  have hsum_le :
      b ≤ s.sum (fun i => ((lam' i : Real) : EReal) * (μ'' i : EReal)) := by
    refine Finset.sum_le_sum ?_
    intro i hi
    by_cases hli : lam' i = 0
    · simp [hli]
    · have hpos : 0 < lam' i := lt_of_le_of_ne (h0' i) (Ne.symm hli)
      exact ereal_mul_le_mul_of_pos_left_general (t := lam' i) hpos (hle' i)
  have hsumμE :
      s.sum (fun i => ((lam' i : Real) : EReal) * (μ'' i : EReal)) = (μ : EReal) := by
    have hsum' :
        s.sum (fun i => ((lam' i : Real) : EReal) * (μ'' i : EReal)) =
          s.sum (fun i => ((lam' i * μ'' i : Real) : EReal)) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      simp [EReal.coe_mul]
    have hsum'' :
        s.sum (fun i => ((lam' i * μ'' i : Real) : EReal)) =
          ((s.sum (fun i => lam' i * μ'' i) : ℝ) : EReal) := by
      simpa using ereal_sum_coe s (fun i => lam' i * μ'' i)
    calc
      s.sum (fun i => ((lam' i : Real) : EReal) * (μ'' i : EReal))
          = ((s.sum (fun i => lam' i * μ'' i) : ℝ) : EReal) := by
              exact hsum'.trans hsum''
      _ = (μ : EReal) := by simp [hsumμ']
  have hdom : ∀ i, x'' i ∈ effectiveDomain Set.univ (f i) :=
    fun i => ⟨μ'' i, (mem_epigraph_univ_iff (f := f i)).2 (hle' i)⟩
  exact ⟨s, lam', x'', h0', hzero', hsum1', hsumx', hdom, hsum_le.trans_eq hsumμE⟩

/-- The convex hull of a family of proper convex functions at `x` is the infimum of
their weighted extended-real values over finitely supported convex combinations
of points with barycenter `x`, using one representative per label. -/
theorem convexHullFunctionFamily_eq_sInf_convexCombination {n : Nat} {ι : Sort _}
    {f : ι → (Fin n → Real) → EReal}
    (hf : ∀ i, ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) (f i)) :
    ∀ x : Fin n → Real,
      convexHullFunctionFamily f x =
        sInf { z : EReal |
          ∃ (s : Finset ι) (lam : ι → Real) (x' : ι → (Fin n → Real)),
            (∀ i, 0 ≤ lam i) ∧
            (∀ i, i ∉ s → lam i = 0) ∧
            (s.sum (fun i => lam i) = 1) ∧
            (s.sum (fun i => lam i • x' i) = x) ∧
            z = s.sum (fun i => ((lam i : Real) : EReal) * f i (x' i)) } := by
  classical
  intro x
  let A : Set ℝ :=
    { μ : ℝ |
      (x, μ) ∈
        convexHull ℝ (⋃ i, epigraph (S := (Set.univ : Set (Fin n → Real))) (f i)) }
  let A' : Set EReal := (fun μ : ℝ => (μ : EReal)) '' A
  let B : Set EReal :=
    { z : EReal |
      ∃ (s : Finset ι) (lam : ι → Real) (x' : ι → (Fin n → Real)),
        (∀ i, 0 ≤ lam i) ∧
        (∀ i, i ∉ s → lam i = 0) ∧
        (s.sum (fun i => lam i) = 1) ∧
        (s.sum (fun i => lam i • x' i) = x) ∧
        z = s.sum (fun i => ((lam i : Real) : EReal) * f i (x' i)) }
  have hle : sInf B ≤ sInf A' := by
    refine le_sInf ?_
    intro z hz
    rcases hz with ⟨μ, hμ, rfl⟩
    obtain ⟨s, lam, x', h0, hzero, hsum1, hsumx, _, hcost⟩ :=
      exists_domain_convexCombination_cost_le_of_mem_convexHull_union_epigraph hf hμ
    exact (sInf_le (s := B) ⟨s, lam, x', h0, hzero, hsum1, hsumx, rfl⟩).trans hcost
  have hge : sInf A' ≤ sInf B := by
    refine le_sInf ?_
    intro z hz
    rcases hz with ⟨s, lam, x', h0, hzero, hsum1, hsumx, rfl⟩
    by_cases hztop :
        (s.sum (fun i => ((lam i : Real) : EReal) * f i (x' i)) = ⊤)
    · simp [hztop]
    · have hnot_top_pos : ∀ i ∈ s, 0 < lam i → f i (x' i) ≠ ⊤ := by
        intro i hi hpos
        by_contra htop
        have hposE : (0 : EReal) < (lam i : EReal) := (EReal.coe_pos).2 hpos
        have hterm_top :
            ((lam i : Real) : EReal) * f i (x' i) = ⊤ := by
          simpa [htop] using (EReal.mul_top_of_pos (x := (lam i : EReal)) hposE)
        have hsum_top :
            s.sum (fun i => ((lam i : Real) : EReal) * f i (x' i)) = ⊤ := by
          refine sum_eq_top_of_term_top s _ hi hterm_top ?_
          intro j hj
          have hne_bot : f j (x' j) ≠ ⊥ := (hf j).2.2 (x' j) (by simp)
          refine (EReal.mul_ne_bot ((lam j : Real) : EReal) (f j (x' j))).2 ?_
          refine ⟨?_, ?_, ?_, ?_⟩
          · left
            exact EReal.coe_ne_bot _
          · right
            exact hne_bot
          · left
            exact EReal.coe_ne_top _
          · left
            exact (EReal.coe_nonneg).2 (h0 j)
        exact hztop hsum_top
      have hx0 : ∀ i, ∃ x0, f i x0 ≠ ⊤ := by
        intro i
        exact exists_point_ne_top_of_proper (hf i)
      let x0 : ι → (Fin n → Real) := fun i => Classical.choose (hx0 i)
      have hx0top : ∀ i, f i (x0 i) ≠ ⊤ := by
        intro i
        exact Classical.choose_spec (hx0 i)
      let x'' : ι → (Fin n → Real) := fun i => if lam i = 0 then x0 i else x' i
      have hsumx' :
          s.sum (fun i => lam i • x'' i) = x := by
        have hsum_eq :
            s.sum (fun i => lam i • x'' i) =
              s.sum (fun i => lam i • x' i) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          by_cases hli : lam i = 0
          · simp [x'', hli]
          · simp [x'', hli]
        simpa [hsum_eq] using hsumx
      have hnot_top : ∀ i, f i (x'' i) ≠ ⊤ := by
        intro i
        by_cases hli : lam i = 0
        · simp [x'', hli, hx0top]
        · have hi : i ∈ s := by
            by_contra hi
            exact hli (hzero i hi)
          have hpos : 0 < lam i := lt_of_le_of_ne (h0 i) (Ne.symm hli)
          have hnot : f i (x' i) ≠ ⊤ := hnot_top_pos i hi hpos
          simp [x'', hli, hnot]
      have hnot_bot : ∀ i, f i (x'' i) ≠ ⊥ := by
        intro i
        exact (hf i).2.2 (x'' i) (by simp)
      let μ' : ι → Real := fun i => (f i (x'' i)).toReal
      have hleμ' : ∀ i, f i (x'' i) ≤ (μ' i : EReal) := by
        intro i
        have htop : f i (x'' i) ≠ ⊤ := hnot_top i
        have hbot : f i (x'' i) ≠ ⊥ := hnot_bot i
        have hcoe : ((f i (x'' i)).toReal : EReal) = f i (x'' i) :=
          EReal.coe_toReal htop hbot
        simp [μ', hcoe]
      let μ : Real := s.sum (fun i => lam i * μ' i)
      have hmem :
          (x, μ) ∈
            convexHull ℝ (⋃ i, epigraph (S := (Set.univ : Set (Fin n → Real))) (f i)) := by
        refine
          mem_convexHull_union_epigraph_of_finset_combo (f := f) (x := x) (s := s)
            (lam := lam) (x' := x'') (μ' := μ') h0 hsum1 hsumx' hleμ'
      have hmem' : (μ : EReal) ∈ A' := by
        refine ⟨μ, ?_, rfl⟩
        simpa [A] using hmem
      have hleA : sInf A' ≤ (μ : EReal) := sInf_le hmem'
      have hsum_x'' :
          s.sum (fun i => ((lam i : Real) : EReal) * f i (x'' i)) =
            s.sum (fun i => ((lam i : Real) : EReal) * f i (x' i)) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        by_cases hli : lam i = 0
        · simp [x'', hli]
        · simp [x'', hli]
      have hsum_toReal :
          s.sum (fun i => ((lam i : Real) : EReal) * f i (x'' i)) = (μ : EReal) := by
        have hsum' :
            s.sum (fun i => ((lam i : Real) : EReal) * f i (x'' i)) =
              s.sum (fun i => ((lam i * μ' i : Real) : EReal)) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          have htop : f i (x'' i) ≠ ⊤ := hnot_top i
          have hbot : f i (x'' i) ≠ ⊥ := hnot_bot i
          have hcoe : (μ' i : EReal) = f i (x'' i) := by
            simpa [μ'] using (EReal.coe_toReal htop hbot)
          calc
            ((lam i : Real) : EReal) * f i (x'' i)
                = ((lam i : Real) : EReal) * (μ' i : EReal) := by
                    simp [hcoe]
            _ = ((lam i * μ' i : Real) : EReal) := by simp [EReal.coe_mul]
        have hsum'' :
            s.sum (fun i => ((lam i * μ' i : Real) : EReal)) =
              ((s.sum (fun i => lam i * μ' i) : ℝ) : EReal) := by
          simpa using
            ereal_sum_coe s (fun i => lam i * μ' i)
        calc
          s.sum (fun i => ((lam i : Real) : EReal) * f i (x'' i))
              = ((s.sum (fun i => lam i * μ' i) : ℝ) : EReal) := by
                  exact hsum'.trans hsum''
          _ = (μ : EReal) := rfl
      have hz_eq :
          (μ : EReal) =
            s.sum (fun i => ((lam i : Real) : EReal) * f i (x' i)) := by
        exact hsum_toReal.symm.trans hsum_x''
      simpa [hz_eq] using hleA
  have hEq : sInf A' = sInf B := le_antisymm hge hle
  simpa [convexHullFunctionFamily_eq_inf_section_ereal, A, A', B] using hEq

/-- For a family of proper convex functions, its convex hull at `x` is the infimum of
the costs of finitely supported convex combinations with barycenter `x` whose
representative at every label belongs to the effective domain of that member. -/
theorem convexHullFunctionFamily_eq_sInf_convexCombination_in_domain {n : Nat} {ι : Sort _}
    {f : ι → (Fin n → Real) → EReal}
    (hf : ∀ i, ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) (f i)) :
    ∀ x : Fin n → Real,
      convexHullFunctionFamily f x =
        sInf { z : EReal |
          ∃ (s : Finset ι) (lam : ι → Real) (x' : ι → (Fin n → Real)),
            (∀ i, 0 ≤ lam i) ∧
            (∀ i, i ∉ s → lam i = 0) ∧
            (s.sum (fun i => lam i) = 1) ∧
            (s.sum (fun i => lam i • x' i) = x) ∧
            (∀ i, x' i ∈ effectiveDomain Set.univ (f i)) ∧
            z = s.sum (fun i => ((lam i : Real) : EReal) * f i (x' i)) } := by
  intro x
  apply le_antisymm
  · rw [convexHullFunctionFamily_eq_sInf_convexCombination hf x]
    apply le_sInf
    rintro z ⟨s, lam, x', h0, hzero, hsum1, hsumx, _, rfl⟩
    exact sInf_le ⟨s, lam, x', h0, hzero, hsum1, hsumx, rfl⟩
  · rw [convexHullFunctionFamily_eq_inf_section_ereal]
    apply le_sInf
    rintro z ⟨μ, hμ, rfl⟩
    obtain ⟨s, lam, x', h0, hzero, hsum1, hsumx, hdom, hcost⟩ :=
      exists_domain_convexCombination_cost_le_of_mem_convexHull_union_epigraph hf hμ
    exact le_trans (sInf_le ⟨s, lam, x', h0, hzero, hsum1, hsumx, hdom, rfl⟩) hcost

/-- For shifted singleton indicators, the infimum of weighted costs equals the
infimum obtained by using the singleton points as representatives and the shifts as costs. -/
private lemma sInf_convexCombination_singletonIndicator_eq {n : Nat} {ι : Sort _}
    (a : ι → Fin n → Real) (alpha : ι → Real) (x : Fin n → Real) :
    sInf { z : EReal |
      ∃ (s : Finset ι) (lam : ι → Real) (x' : ι → (Fin n → Real)),
        (∀ i, 0 ≤ lam i) ∧
        (∀ i, i ∉ s → lam i = 0) ∧
        (s.sum (fun i => lam i) = 1) ∧
        (s.sum (fun i => lam i • x' i) = x) ∧
        z = s.sum (fun i => ((lam i : Real) : EReal) *
          (extendedIndicator ({a i} : Set (Fin n → Real)) (x' i) + (alpha i : EReal))) }
      =
    sInf { z : EReal |
      ∃ (s : Finset ι) (lam : ι → Real),
        (∀ i, 0 ≤ lam i) ∧
        (∀ i, i ∉ s → lam i = 0) ∧
        (s.sum (fun i => lam i) = 1) ∧
        (s.sum (fun i => lam i • a i) = x) ∧
        z = s.sum (fun i => ((lam i : Real) : EReal) * (alpha i : EReal)) } := by
  classical
  let B : Set EReal :=
    { z : EReal |
      ∃ (s : Finset ι) (lam : ι → Real) (x' : ι → (Fin n → Real)),
        (∀ i, 0 ≤ lam i) ∧
        (∀ i, i ∉ s → lam i = 0) ∧
        (s.sum (fun i => lam i) = 1) ∧
        (s.sum (fun i => lam i • x' i) = x) ∧
        z = s.sum (fun i => ((lam i : Real) : EReal) *
          (extendedIndicator ({a i} : Set (Fin n → Real)) (x' i) + (alpha i : EReal))) }
  let B' : Set EReal :=
    { z : EReal |
      ∃ (s : Finset ι) (lam : ι → Real),
        (∀ i, 0 ≤ lam i) ∧
        (∀ i, i ∉ s → lam i = 0) ∧
        (s.sum (fun i => lam i) = 1) ∧
        (s.sum (fun i => lam i • a i) = x) ∧
        z = s.sum (fun i => ((lam i : Real) : EReal) * (alpha i : EReal)) }
  have hle : sInf B ≤ sInf B' := by
    refine le_sInf ?_
    intro z hz
    rcases hz with ⟨s, lam, h0, hzero, hsum1, hsumx, rfl⟩
    refine sInf_le ?_
    refine ⟨s, lam, (fun i => a i), h0, hzero, hsum1, ?_, ?_⟩
    · simpa using hsumx
    · simp only [extendedIndicator_singleton_add_const_apply]
  have hge : sInf B' ≤ sInf B := by
    refine le_sInf ?_
    intro z hz
    rcases hz with ⟨s, lam, x', h0, hzero, hsum1, hsumx, rfl⟩
    by_cases hztop :
        s.sum (fun i => ((lam i : Real) : EReal) *
          (extendedIndicator ({a i} : Set (Fin n → Real)) (x' i) + (alpha i : EReal))) = ⊤
    · simp [hztop]
    · have hxa : ∀ i ∈ s, lam i ≠ 0 → x' i = a i := by
        intro i hi hne
        by_contra hneq
        have hpos : 0 < lam i := lt_of_le_of_ne (h0 i) (Ne.symm hne)
        have hposE : (0 : EReal) < (lam i : EReal) := (EReal.coe_pos).2 hpos
        have hnotmem : x' i ∉ ({a i} : Set (Fin n → Real)) := by
          simpa only [Set.mem_singleton_iff] using hneq
        have htop :
            extendedIndicator ({a i} : Set (Fin n → Real)) (x' i) + (alpha i : EReal) = ⊤ := by
          rw [extendedIndicator_of_not_mem hnotmem, EReal.top_add_coe]
        have hterm_top :
            ((lam i : Real) : EReal) *
              (extendedIndicator ({a i} : Set (Fin n → Real)) (x' i) + (alpha i : EReal)) = ⊤ := by
          simpa [htop] using (EReal.mul_top_of_pos (x := (lam i : EReal)) hposE)
        have hbot :
            ∀ j ∈ s,
              ((lam j : Real) : EReal) *
                (extendedIndicator ({a j} : Set (Fin n → Real)) (x' j)
                  + (alpha j : EReal)) ≠ ⊥ := by
          intro j hj
          have hne_bot :
              extendedIndicator ({a j} : Set (Fin n → Real)) (x' j) + (alpha j : EReal) ≠ ⊥ := by
            by_cases hxj : x' j = a j
            · rw [hxj, extendedIndicator_singleton_add_const_apply]
              exact EReal.coe_ne_bot _
            · have hnotmem : x' j ∉ ({a j} : Set (Fin n → Real)) := by
                simpa only [Set.mem_singleton_iff] using hxj
              rw [extendedIndicator_of_not_mem hnotmem, EReal.top_add_coe]
              exact top_ne_bot
          refine
            (EReal.mul_ne_bot ((lam j : Real) : EReal)
              (extendedIndicator ({a j} : Set (Fin n → Real)) (x' j) + (alpha j : EReal))).2 ?_
          refine ⟨?_, ?_, ?_, ?_⟩
          · left
            exact EReal.coe_ne_bot _
          · right
            exact hne_bot
          · left
            exact EReal.coe_ne_top _
          · left
            exact (EReal.coe_nonneg).2 (h0 j)
        have hsum_top :
            s.sum (fun i => ((lam i : Real) : EReal) *
              (extendedIndicator ({a i} : Set (Fin n → Real)) (x' i) + (alpha i : EReal))) = ⊤ := by
          exact
            sum_eq_top_of_term_top (s := s)
              (f := fun i => ((lam i : Real) : EReal) *
                (extendedIndicator ({a i} : Set (Fin n → Real)) (x' i) + (alpha i : EReal)))
              (i := i) hi hterm_top hbot
        exact hztop hsum_top
      have hsumx' : s.sum (fun i => lam i • a i) = x := by
        have hsumx'' :
            s.sum (fun i => lam i • a i) =
              s.sum (fun i => lam i • x' i) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          by_cases hli : lam i = 0
          · simp [hli]
          · have hxa' : x' i = a i := hxa i hi hli
            simp [hxa']
        exact hsumx''.trans hsumx
      have hsum_alpha :
          s.sum (fun i => ((lam i : Real) : EReal) *
            (extendedIndicator ({a i} : Set (Fin n → Real)) (x' i) + (alpha i : EReal))) =
            s.sum (fun i => ((lam i : Real) : EReal) * (alpha i : EReal)) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        by_cases hli : lam i = 0
        · simp [hli]
        · have hxa' : x' i = a i := hxa i hi hli
          simp only [hxa', extendedIndicator_singleton_add_const_apply]
      have hzmem :
          s.sum (fun i => ((lam i : Real) : EReal) *
            (extendedIndicator ({a i} : Set (Fin n → Real)) (x' i) + (alpha i : EReal))) ∈ B' := by
        refine ⟨s, lam, h0, hzero, hsum1, hsumx', ?_⟩
        simp [hsum_alpha]
      exact sInf_le hzmem
  have hEq : sInf B = sInf B' := le_antisymm hle hge
  simpa [B, B'] using hEq

/-- Suppose `f_i(x) = δ(x | a_i) + alpha_i`, so `f_i(x) = alpha_i` when
`x = a_i` and `f_i(x) = +∞` otherwise. Let `f` be the convex hull of `{f_i}`. Then `f`
is the greatest convex function with `f(a_i) ≤ alpha_i` for all `i`, and
`f(x) = inf { Σ_i lambda_i alpha_i | Σ_i lambda_i a_i = x }`, where the infimum ranges
over convex combinations with only finitely many nonzero coefficients. -/
theorem convexHullFunctionFamily_singletonIndicator {n : Nat} {ι : Sort _}
    (a : ι → Fin n → Real) (alpha : ι → Real) :
    let f : (Fin n → Real) → EReal :=
      convexHullFunctionFamily
        (fun i x =>
          extendedIndicator ({a i} : Set (Fin n → Real)) x + (alpha i : EReal));
    (ConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f ∧
      (∀ i, f (a i) ≤ (alpha i : EReal)) ∧
      ∀ h : (Fin n → Real) → EReal,
        ConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) h →
        (∀ i, h (a i) ≤ (alpha i : EReal)) →
        h ≤ f)
    ∧
    (∀ x : Fin n → Real,
      f x =
        sInf { z : EReal |
          ∃ (s : Finset ι) (lam : ι → Real),
            (∀ i, 0 ≤ lam i) ∧
            (∀ i, i ∉ s → lam i = 0) ∧
            (s.sum (fun i => lam i) = 1) ∧
            (s.sum (fun i => lam i • a i) = x) ∧
            z = s.sum (fun i => ((lam i : Real) : EReal) * (alpha i : EReal)) }) := by
  classical
  let fi : ι → (Fin n → Real) → EReal :=
    fun i x => extendedIndicator ({a i} : Set (Fin n → Real)) x + (alpha i : EReal)
  let f : (Fin n → Real) → EReal := convexHullFunctionFamily fi
  have hmain :
      (ConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f ∧
        (∀ i, f (a i) ≤ (alpha i : EReal)) ∧
        ∀ h : (Fin n → Real) → EReal,
          ConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) h →
          (∀ i, h (a i) ≤ (alpha i : EReal)) →
          h ≤ f)
      ∧
      (∀ x : Fin n → Real,
        f x =
          sInf { z : EReal |
            ∃ (s : Finset ι) (lam : ι → Real),
              (∀ i, 0 ≤ lam i) ∧
              (∀ i, i ∉ s → lam i = 0) ∧
              (s.sum (fun i => lam i) = 1) ∧
              (s.sum (fun i => lam i • a i) = x) ∧
              z = s.sum (fun i => ((lam i : Real) : EReal) * (alpha i : EReal)) }) := by
    have hgreat :
        ConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f ∧
          (∀ i, f ≤ fi i) ∧
          ∀ h : (Fin n → Real) → EReal,
            ConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) h →
            (∀ i, h ≤ fi i) →
            h ≤ f := by
      simpa [f] using (convexHullFunctionFamily_greatest_convex_minorant (f := fi))
    have hconv : ConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) f := hgreat.1
    have hle : ∀ i, f ≤ fi i := hgreat.2.1
    have hmax :
        ∀ h : (Fin n → Real) → EReal,
          ConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) h →
          (∀ i, h ≤ fi i) →
          h ≤ f := hgreat.2.2
    refine And.intro ?_ ?_
    · refine And.intro hconv ?_
      refine And.intro ?_ ?_
      · intro i
        have hle_ai : f (a i) ≤ fi i (a i) := (hle i) (a i)
        simpa only [fi, extendedIndicator_singleton_add_const_apply] using hle_ai
      · intro h hh hle_at
        have hle_fi : ∀ i, h ≤ fi i := by
          intro i
          exact
            le_extendedIndicator_singleton_add_const (a i) (alpha i) (hle_at i)
        exact hmax h hh hle_fi
    · intro x
      have hproper :
          ∀ i, ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) (fi i) := by
        intro i
        exact
          properConvexFunctionOn_extendedIndicator_add_const_singleton (a i) (alpha i)
      have hformula :
          f x =
            sInf { z : EReal |
              ∃ (s : Finset ι) (lam : ι → Real) (x' : ι → (Fin n → Real)),
                (∀ i, 0 ≤ lam i) ∧
                (∀ i, i ∉ s → lam i = 0) ∧
                (s.sum (fun i => lam i) = 1) ∧
                (s.sum (fun i => lam i • x' i) = x) ∧
                z = s.sum (fun i => ((lam i : Real) : EReal) * (fi i (x' i))) } := by
        simpa [f] using
          (convexHullFunctionFamily_eq_sInf_convexCombination (f := fi) hproper x)
      have hformula' :
          f x =
            sInf { z : EReal |
              ∃ (s : Finset ι) (lam : ι → Real) (x' : ι → (Fin n → Real)),
                (∀ i, 0 ≤ lam i) ∧
                (∀ i, i ∉ s → lam i = 0) ∧
                (s.sum (fun i => lam i) = 1) ∧
                (s.sum (fun i => lam i • x' i) = x) ∧
                z = s.sum (fun i => ((lam i : Real) : EReal) *
                  (extendedIndicator ({a i} : Set (Fin n → Real)) (x' i)
                    + (alpha i : EReal))) } := by
        simpa [fi] using hformula
      calc
        f x =
            sInf { z : EReal |
              ∃ (s : Finset ι) (lam : ι → Real) (x' : ι → (Fin n → Real)),
                (∀ i, 0 ≤ lam i) ∧
                (∀ i, i ∉ s → lam i = 0) ∧
                (s.sum (fun i => lam i) = 1) ∧
                (s.sum (fun i => lam i • x' i) = x) ∧
                z = s.sum (fun i => ((lam i : Real) : EReal) *
                  (extendedIndicator ({a i} : Set (Fin n → Real)) (x' i)
                    + (alpha i : EReal))) } := by
            exact hformula'
        _ =
            sInf { z : EReal |
              ∃ (s : Finset ι) (lam : ι → Real),
                (∀ i, 0 ≤ lam i) ∧
                (∀ i, i ∉ s → lam i = 0) ∧
                (s.sum (fun i => lam i) = 1) ∧
                (s.sum (fun i => lam i • a i) = x) ∧
                z = s.sum (fun i => ((lam i : Real) : EReal) * (alpha i : EReal)) } := by
            simpa using (sInf_convexCombination_singletonIndicator_eq (a := a) (alpha := alpha) (x := x))
  simpa [f, fi] using hmain

/-- The convex hull of a finite family of proper convex functions at `x` is the
infimum of weighted values over convex combinations with barycenter `x`, summed over all
indices in `Finset.univ`. -/
lemma convexHullFunctionFamily_eq_sInf_convexCombination_univ {n : Nat} {ι : Type*} [Fintype ι]
    {f : ι → (Fin n → Real) → EReal}
    (hf : ∀ i, ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) (f i)) :
    ∀ x : Fin n → Real,
      convexHullFunctionFamily f x =
        sInf { z : EReal |
          ∃ (lam : ι → Real) (x' : ι → (Fin n → Real)),
            (∀ i, 0 ≤ lam i) ∧
            (Finset.univ.sum (fun i => lam i) = 1) ∧
            (Finset.univ.sum (fun i => lam i • x' i) = x) ∧
            z = Finset.univ.sum (fun i => ((lam i : Real) : EReal) * f i (x' i)) } := by
  classical
  intro x
  let B : Set EReal :=
    { z : EReal |
      ∃ (s : Finset ι) (lam : ι → Real) (x' : ι → (Fin n → Real)),
        (∀ i, 0 ≤ lam i) ∧
        (∀ i, i ∉ s → lam i = 0) ∧
        (s.sum (fun i => lam i) = 1) ∧
        (s.sum (fun i => lam i • x' i) = x) ∧
        z = s.sum (fun i => ((lam i : Real) : EReal) * f i (x' i)) }
  let B' : Set EReal :=
    { z : EReal |
      ∃ (lam : ι → Real) (x' : ι → (Fin n → Real)),
        (∀ i, 0 ≤ lam i) ∧
        (Finset.univ.sum (fun i => lam i) = 1) ∧
        (Finset.univ.sum (fun i => lam i • x' i) = x) ∧
        z = Finset.univ.sum (fun i => ((lam i : Real) : EReal) * f i (x' i)) }
  have hle : sInf B ≤ sInf B' := by
    refine le_sInf ?_
    intro z hz
    rcases hz with ⟨lam, x', h0, hsum1, hsumx, rfl⟩
    refine sInf_le ?_
    refine ⟨Finset.univ, lam, x', h0, ?_, ?_, ?_, rfl⟩
    · intro i hi
      exfalso
      simp at hi
    · simpa using hsum1
    · simpa using hsumx
  have hge : sInf B' ≤ sInf B := by
    refine le_sInf ?_
    intro z hz
    rcases hz with ⟨s, lam, x', h0, hzero, hsum1, hsumx, rfl⟩
    have hsum1' :
        s.sum (fun i => lam i) = Finset.univ.sum (fun i => lam i) := by
      refine Finset.sum_subset (s₁ := s) (s₂ := Finset.univ) ?_ ?_
      · intro i hi
        exact Finset.mem_univ i
      · intro i hi hnot
        simp [hzero i hnot]
    have hsum1'' : Finset.univ.sum (fun i => lam i) = 1 := by
      simpa [hsum1'] using hsum1
    have hsumx' :
        s.sum (fun i => lam i • x' i) =
          Finset.univ.sum (fun i => lam i • x' i) := by
      refine Finset.sum_subset (s₁ := s) (s₂ := Finset.univ) ?_ ?_
      · intro i hi
        exact Finset.mem_univ i
      · intro i hi hnot
        simp [hzero i hnot]
    have hsumx'' : Finset.univ.sum (fun i => lam i • x' i) = x := by
      simpa [hsumx'] using hsumx
    have hsumz' :
        s.sum (fun i => ((lam i : Real) : EReal) * f i (x' i)) =
          Finset.univ.sum (fun i => ((lam i : Real) : EReal) * f i (x' i)) := by
      refine Finset.sum_subset (s₁ := s) (s₂ := Finset.univ) ?_ ?_
      · intro i hi
        exact Finset.mem_univ i
      · intro i hi hnot
        simp [hzero i hnot]
    refine sInf_le ?_
    refine ⟨lam, x', h0, hsum1'', hsumx'', ?_⟩
    simp [hsumz']
  have hEq : sInf B = sInf B' := le_antisymm hle hge
  have hmain := convexHullFunctionFamily_eq_sInf_convexCombination (f := f) hf x
  simpa [B, B'] using hmain.trans hEq

/-- Reindexing a function family by an equivalence does not change its convex hull. -/
theorem ERealConvex.hullFamily_reindex {n : ℕ} {ι κ : Sort _}
    (e : ι ≃ κ) (g : ι → (Fin n → ℝ) → EReal) :
    convexHullFunctionFamily (fun k => g (e.symm k)) = convexHullFunctionFamily g := by
  classical
  have hunion :
      (⋃ k, epigraph (Set.univ : Set (Fin n → ℝ)) (g (e.symm k))) =
        ⋃ i, epigraph (Set.univ : Set (Fin n → ℝ)) (g i) := by
    ext p
    constructor
    · intro hp
      rcases Set.mem_iUnion.mp hp with ⟨k, hk⟩
      refine Set.mem_iUnion.mpr ?_
      refine ⟨e.symm k, ?_⟩
      simpa using hk
    · intro hp
      rcases Set.mem_iUnion.mp hp with ⟨i, hi⟩
      refine Set.mem_iUnion.mpr ?_
      refine ⟨e i, ?_⟩
      simpa using hi
  rw [convexHullFunctionFamily_eq_inf_section_ereal (fun k => g (e.symm k)),
    convexHullFunctionFamily_eq_inf_section_ereal g, hunion]

namespace ReasLib.Analysis.Convex

/-- If an extended-real function on ℝⁿ takes a value below `⊤`, its convex hull also
takes a value below `⊤`. The value may be `⊥`. -/
lemma convexHullFunction_exists_ne_top {n : Nat}
    {f : (Fin n → Real) → EReal} :
    (∃ x, f x ≠ (⊤ : EReal)) → ∃ x, convexHullFunction f x ≠ (⊤ : EReal) := by
  intro h
  rcases h with ⟨x, hx⟩
  rcases (convexHullFunction_greatest_convex_minorant (g := f)) with ⟨_hconv, hle, -⟩
  refine ⟨x, ?_⟩
  intro htop
  have htop_le : (⊤ : EReal) ≤ f x := by
    simpa [htop] using hle x
  have htop_eq : f x = (⊤ : EReal) := (top_le_iff).1 htop_le
  exact hx htop_eq

/-- For an extended-real function on ℝⁿ with some value below `⊤`, the positively
homogeneous convex function generated by its convex hull is, away from zero, the
pointwise infimum of the positive right scalar multiples of that hull. -/
lemma posHomGen_convexHull_eq_sInf_pos_smul {n : Nat}
    {f : (Fin n → Real) → EReal}
    (hfinite : ∃ x, f x ≠ (⊤ : EReal)) :
    ∀ x : Fin n → Real,
      x ≠ 0 →
        positivelyHomogeneousConvexFunctionGenerated (convexHullFunction f) x =
          sInf { z : EReal |
            ∃ lam : Real, 0 < lam ∧
              z = rightScalarMultiple (convexHullFunction f) lam x } := by
  intro x hx
  exact (infimumRepresentation_posHomogeneousHull
    (convexFunctionOn_convexHullFunction f)
    (convexHullFunction_exists_ne_top hfinite)).2 x (Or.inl hx)

/-- The convex hull of a nonempty family of proper convex functions on ℝⁿ is convex
and has a value strictly below `⊤`. -/
lemma convexHullFunctionFamily_convex_and_exists_ne_top {n : Nat} {ι : Sort _}
    {fᵢ : ι → (Fin n → Real) → EReal}
    (hf : ∀ i, ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) (fᵢ i))
    (hI : Nonempty ι) :
    ConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) (convexHullFunctionFamily fᵢ) ∧
      ∃ x, convexHullFunctionFamily fᵢ x ≠ (⊤ : EReal) := by
  classical
  rcases (convexHullFunctionFamily_greatest_convex_minorant (f := fᵢ)) with
    ⟨hconv, hle, -⟩
  rcases hI with ⟨i0⟩
  have hne_epi :
      Set.Nonempty (epigraph (Set.univ : Set (Fin n → Real)) (fᵢ i0)) :=
    (hf i0).2.1
  have hne_eff :
      Set.Nonempty (effectiveDomain (Set.univ : Set (Fin n → Real)) (fᵢ i0)) :=
    (nonempty_epigraph_iff_nonempty_effectiveDomain (S := Set.univ) (f := fᵢ i0)).1 hne_epi
  rcases hne_eff with ⟨x0, hx0⟩
  have hx0_ne_top : fᵢ i0 x0 ≠ (⊤ : EReal) :=
    mem_effectiveDomain_imp_ne_top (S := Set.univ) (f := fᵢ i0) (x := x0) hx0
  have hle0 : convexHullFunctionFamily fᵢ x0 ≤ fᵢ i0 x0 := hle i0 x0
  have hx0_g_ne_top : convexHullFunctionFamily fᵢ x0 ≠ (⊤ : EReal) := by
    intro htop
    have htop_le : (⊤ : EReal) ≤ fᵢ i0 x0 := by simpa [htop] using hle0
    have htop_eq : fᵢ i0 x0 = (⊤ : EReal) := (top_le_iff).1 htop_le
    exact hx0_ne_top htop_eq
  exact ⟨hconv, ⟨x0, hx0_g_ne_top⟩⟩

/-- Away from the origin, the positively homogeneous convex function generated by
the convex hull of a nonempty family of proper convex functions is the pointwise
infimum of its positive right scalar multiples. -/
lemma posHomGen_convexHullFamily_eq_sInf_pos_rightScalarMultiple {n : Nat} {ι : Sort _}
    {fᵢ : ι → (Fin n → Real) → EReal}
    (hf : ∀ i, ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) (fᵢ i))
    (hI : Nonempty ι) :
    ∀ x : Fin n → Real,
      x ≠ 0 →
        positivelyHomogeneousConvexFunctionGenerated (convexHullFunctionFamily fᵢ) x =
          sInf { z : EReal |
            ∃ lam : Real, 0 < lam ∧
              z = rightScalarMultiple (convexHullFunctionFamily fᵢ) lam x } := by
  intro x hx
  obtain ⟨hconv, hfinite⟩ :=
    convexHullFunctionFamily_convex_and_exists_ne_top (hf := hf) hI
  have hmain :=
    (infimumRepresentation_posHomogeneousHull (n := n)
      (h := convexHullFunctionFamily fᵢ) hconv hfinite).2
  have hmain' := hmain x (Or.inl hx)
  simpa using hmain'

/-- The convex hull function of an empty family is identically `⊤`. -/
lemma convexHullFunctionFamily_eq_top_of_isEmpty {n : Nat} {ι : Sort _}
    {fᵢ : ι → (Fin n → Real) → EReal} (hI : IsEmpty ι) :
    ∀ x : Fin n → Real, convexHullFunctionFamily fᵢ x = (⊤ : EReal) := by
  intro x
  have hunion : (⋃ i, epigraph (Set.univ : Set (Fin n → Real)) (fᵢ i)) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨i, _⟩ := Set.mem_iUnion.mp hp
    exact hI.false i
  simp [convexHullFunctionFamily, hunion, convexHull_empty]

/-- In the empty-index case, the generated positively homogeneous convex function is `⊤` off zero. -/
lemma posHomGen_convexHullFamily_eq_top_of_isEmpty {n : Nat} {ι : Sort _}
    {fᵢ : ι → (Fin n → Real) → EReal}
    (hI : IsEmpty ι) :
    ∀ x : Fin n → Real,
      x ≠ 0 →
        positivelyHomogeneousConvexFunctionGenerated (convexHullFunctionFamily fᵢ) x = (⊤ : EReal) := by
  classical
  intro x hx
  have htop : ∀ y, convexHullFunctionFamily fᵢ y = (⊤ : EReal) :=
    convexHullFunctionFamily_eq_top_of_isEmpty hI
  have hconv :
      ConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) (convexHullFunctionFamily fᵢ) := by
    simpa using (convexHullFunctionFamily_greatest_convex_minorant (f := fᵢ)).1
  have hcone_zero :
      ∀ {p : (Fin n → Real) × Real},
        p ∈ convexConeGeneratedEpigraph (convexHullFunctionFamily fᵢ) → p = 0 := by
    intro p hp
    have hp' :=
      (mem_convexConeGeneratedEpigraph_iff
        (h := convexHullFunctionFamily fᵢ) (hh := hconv) (p := p)).1 hp
    rcases hp' with rfl | ⟨lam, hlam, hmem⟩
    · rfl
    · exfalso
      rcases hmem with ⟨q, hq, rfl⟩
      have hle :
          convexHullFunctionFamily fᵢ q.1 ≤ (q.2 : EReal) :=
        (mem_epigraph_univ_iff (f := convexHullFunctionFamily fᵢ)).1 hq
      have htop_q : convexHullFunctionFamily fᵢ q.1 = (⊤ : EReal) := htop q.1
      have htop_le : (⊤ : EReal) ≤ (q.2 : EReal) := by
        simp [htop_q] at hle
      have htop' : ((q.2 : Real) : EReal) = ⊤ := (top_le_iff).1 htop_le
      exact (EReal.coe_ne_top _ htop').elim
  have hempty :
      { μ : ℝ |
        (x, μ) ∈ convexConeGeneratedEpigraph (convexHullFunctionFamily fᵢ) } =
        (∅ : Set ℝ) := by
    ext μ
    constructor
    · intro hμ
      have hzero : (x, μ) = 0 := hcone_zero hμ
      have hx0 : x = 0 := by simpa using congrArg Prod.fst hzero
      exact (hx hx0).elim
    · intro hμ
      cases hμ
  simp [positivelyHomogeneousConvexFunctionGenerated, hempty]

end ReasLib.Analysis.Convex

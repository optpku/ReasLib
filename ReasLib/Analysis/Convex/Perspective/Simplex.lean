/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yifan Bai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.StdSimplex
public import ReasLib.Analysis.Convex.Perspective.RightScalarMultiple
public import ReasLib.Data.EReal.FiniteSum
public import ReasLib.LinearAlgebra.CoordinateProjection
import ReasLib.Algebra.BigOperators.FiniteSum
import ReasLib.Analysis.Convex.ExtendedIndicator
import ReasLib.Analysis.Convex.LinearImage
import ReasLib.Order.FiniteFamily
public import ReasLib.Analysis.Convex.StandardSimplex

/-!
# Infima of perspectives over simplex weights

For a finite family of proper extended-real convex functions, taking the
infimum over standard-simplex scales of the sum of the corresponding
perspectives preserves convexity. The same holds when the sum is replaced
by a supremum.

A further construction minimizes the supremum over both simplex scales and
component points constrained to sum to the input. The resulting function is
again convex.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 5.
-/

public section

open scoped BigOperators

namespace ERealFunction

/-- Select one scale coordinate followed by the full point block of a packed vector. -/
private def lamXLinearMap {n m : Nat} (i : Fin m) :
    (Fin (n + m) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
  LinearMap.funLeft ℝ ℝ (Fin.cons (Fin.natAdd n i) (Fin.castAdd m))

/-- Each perspective remains convex when evaluated on its selected scale and point block. -/
private theorem convexFunctionOn_perspective_coord {n m : Nat}
    {f : Fin m → (Fin n → ℝ) → EReal}
    (hf : ∀ i, ProperConvexFunctionOn Set.univ (f i)) (i : Fin m) :
    ConvexFunctionOn Set.univ
      (fun z => rightScalarPerspective (f i) (lamXLinearMap i z)) :=
  convexFunctionOn_precomp_linearMap (lamXLinearMap i) (rightScalarPerspective (f i))
    (perspective_posHomogeneous_convex (hf i)).1.1

/-- The indicator of the vectors whose scale block belongs to the standard simplex is convex. -/
private theorem convexFunctionOn_indicator_simplex_precomp {n m : Nat} :
    ConvexFunctionOn Set.univ
      (fun z => extendedIndicator (standardSimplex ℝ (Fin m)) (projLamLinearMap (n := n) z)) := by
  apply convexFunctionOn_precomp_linearMap (projLamLinearMap (n := n))
    (extendedIndicator (standardSimplex ℝ (Fin m)))
  rw [ConvexFunctionOn, epigraph_univ_eq_realEpigraph]
  exact (extendedIndicator_convex_real_epigraph_iff_convex _).2 (convex_standardSimplex ℝ (Fin m))

/-- Adding the simplex indicator to a convex packed objective that avoids `⊥`
preserves convexity. -/
private theorem convexFunctionOn_add_simplex_indicator {n m : Nat}
    {g : (Fin (n + m) → ℝ) → EReal} (hg : ConvexFunctionOn Set.univ g)
    (hg_ne_bot : ∀ z, g z ≠ ⊥) :
    ConvexFunctionOn Set.univ
      (fun z => extendedIndicator (standardSimplex ℝ (Fin m)) (projLamLinearMap (n := n) z) + g z) := by
  apply (convexFunctionOn_univ_iff_is_convex_function _).2
  exact is_convex_function_pointwise_add
    ((convexFunctionOn_univ_iff_is_convex_function _).1
      (convexFunctionOn_indicator_simplex_precomp (n := n) (m := m)))
    ((convexFunctionOn_univ_iff_is_convex_function _).1 hg)
    (fun z => by
      by_cases hz : projLamLinearMap (n := n) (m := m) z ∈ standardSimplex ℝ (Fin m) <;> simp [hz])
    hg_ne_bot

/-- For an objective that avoids `⊥`, minimizing along a prefix fiber after adding
the simplex indicator is equivalent to minimizing over appended simplex weights. -/
private theorem simplexInf_eq_fiberInf {n m : Nat}
    (g : (Fin (n + m) → ℝ) → EReal) (hg_ne_bot : ∀ z, g z ≠ ⊥) (x : Fin n → ℝ) :
    sInf {v : EReal | ∃ lam ∈ standardSimplex ℝ (Fin m), v = g (Fin.append x lam)} =
      sInf {v : EReal | ∃ z : Fin (n + m) → ℝ, projXLinearMap z = x ∧
        v = extendedIndicator (standardSimplex ℝ (Fin m)) (projLamLinearMap (n := n) z) + g z} := by
  apply le_antisymm
  · apply le_sInf
    rintro v ⟨z, hx, rfl⟩
    by_cases hlam : projLamLinearMap (n := n) (m := m) z ∈ standardSimplex ℝ (Fin m)
    · rw [extendedIndicator_of_mem hlam, zero_add]
      apply sInf_le
      refine ⟨projLamLinearMap z, hlam, ?_⟩
      rw [← hx]
      exact congrArg g Fin.append_castAdd_natAdd.symm
    · rw [extendedIndicator_of_not_mem hlam, EReal.top_add_of_ne_bot (hg_ne_bot z)]
      exact le_top
  · apply le_sInf
    rintro v ⟨lam, hlam, rfl⟩
    apply sInf_le
    refine ⟨Fin.append x lam, projXLinearMap_append x lam, ?_⟩
    rw [projLamLinearMap_append, extendedIndicator_of_mem hlam, zero_add]

/-- The perspective of a function at an appended point and weight vector is the
right scalar multiple at the selected weight, provided that weight is nonnegative. -/
private theorem perspective_append {n m : Nat} (f : (Fin n → ℝ) → EReal)
    (x : Fin n → ℝ) (lam : Fin m → ℝ) (i : Fin m) (hi : 0 ≤ lam i) :
    rightScalarPerspective f (lamXLinearMap i (Fin.append x lam)) =
      rightScalarMultiple f (lam i) x := by
  simp [rightScalarPerspective, lamXLinearMap, LinearMap.funLeft_apply, hi]

/-- For a finite family of proper convex functions on the whole real coordinate
space, the infimum over simplex weights of the sum of their right scalar multiples
evaluated at the same point is convex. -/
theorem convexFunctionOn_inf_sum_perspectives {n m : Nat}
    {f : Fin m → (Fin n → ℝ) → EReal}
    (hf : ∀ i, ProperConvexFunctionOn Set.univ (f i)) :
    ConvexFunctionOn Set.univ (fun x =>
      sInf {v : EReal | ∃ lam ∈ standardSimplex ℝ (Fin m),
        v = ∑ i, rightScalarMultiple (f i) (lam i) x}) := by
  let gsum : (Fin (n + m) → ℝ) → EReal :=
    fun z => ∑ i, rightScalarPerspective (f i) (lamXLinearMap i z)
  have hterm_ne_bot (i : Fin m) (z : Fin (n + m) → ℝ) :
      rightScalarPerspective (f i) (lamXLinearMap i z) ≠ ⊥ :=
    (perspective_posHomogeneous_convex (hf i)).1.2.2 _ (Set.mem_univ _)
  have hsum : ConvexFunctionOn Set.univ gsum := by
    apply (convexFunctionOn_univ_iff_is_convex_function _).2
    simpa [gsum] using
      is_convex_function_fintype_nonneg_weighted_sum
        (fun i => (convexFunctionOn_univ_iff_is_convex_function _).1
          (convexFunctionOn_perspective_coord hf i)) hterm_ne_bot (fun _ => 1)
  have hsum_ne_bot (z : Fin (n + m) → ℝ) : gsum z ≠ ⊥ :=
    EReal.finset_sum_ne_bot _ _ (fun i _ => hterm_ne_bot i z)
  have hfiber := convexFunctionOn_inf_fiber_linearMap (projXLinearMap (n := n) (m := m))
    (fun z => extendedIndicator (standardSimplex ℝ (Fin m)) (projLamLinearMap (n := n) z) + gsum z)
    (convexFunctionOn_add_simplex_indicator hsum hsum_ne_bot)
  convert hfiber using 1
  funext x
  rw [← simplexInf_eq_fiberInf gsum hsum_ne_bot x]
  congr 1
  ext v
  constructor <;> rintro ⟨lam, hlam, hv⟩ <;> refine ⟨lam, hlam, ?_⟩
  all_goals
    have hterm (i : Fin m) := perspective_append (f i) x lam i (hlam.1 i)
    simpa only [gsum, hterm] using hv

/-- The pointwise supremum of the packed perspective functions is convex. -/
private theorem convexFunctionOn_gsup {n m : Nat}
    {f : Fin m → (Fin n → ℝ) → EReal}
    (hf : ∀ i, ProperConvexFunctionOn Set.univ (f i)) :
    ConvexFunctionOn Set.univ
      (fun z => ⨆ i, rightScalarPerspective (f i) (lamXLinearMap i z)) :=
  convexFunctionOn_iSup (convexFunctionOn_perspective_coord hf)

/-- If the family is nonempty, the supremum of its packed perspectives avoids `⊥`. -/
private theorem gsup_ne_bot {n m : Nat} {f : Fin m → (Fin n → ℝ) → EReal}
    (hf : ∀ i, ProperConvexFunctionOn Set.univ (f i)) (hm : 0 < m)
    (z : Fin (n + m) → ℝ) :
    (⨆ i, rightScalarPerspective (f i) (lamXLinearMap i z)) ≠ (⊥ : EReal) := by
  let i : Fin m := ⟨0, hm⟩
  refine ne_of_gt (lt_of_lt_of_le ?_
    (le_iSup (fun j => rightScalarPerspective (f j) (lamXLinearMap j z)) i))
  exact bot_lt_iff_ne_bot.2
    ((perspective_posHomogeneous_convex (hf i)).1.2.2 _ (Set.mem_univ _))

/-- Adding the simplex indicator to the pointwise supremum of a nonempty family
of packed perspectives preserves convexity. -/
private theorem convexFunctionOn_gind_add_gsup {n m : Nat}
    {f : Fin m → (Fin n → ℝ) → EReal}
    (hf : ∀ i, ProperConvexFunctionOn Set.univ (f i)) (hm : 0 < m) :
    ConvexFunctionOn Set.univ (fun z =>
      extendedIndicator (standardSimplex ℝ (Fin m)) (projLamLinearMap (n := n) z) +
        ⨆ i, rightScalarPerspective (f i) (lamXLinearMap i z)) :=
  convexFunctionOn_add_simplex_indicator (convexFunctionOn_gsup hf) (gsup_ne_bot hf hm)

/-- For a finite family of proper convex functions on the whole real coordinate
space, the infimum over simplex weights of the supremum of their right scalar
multiples evaluated at the same point is convex. -/
theorem convexFunctionOn_inf_iSup_perspectives {n m : Nat}
    {f : Fin m → (Fin n → ℝ) → EReal}
    (hf : ∀ i, ProperConvexFunctionOn Set.univ (f i)) :
    ConvexFunctionOn Set.univ (fun x =>
      sInf {v : EReal | ∃ lam ∈ standardSimplex ℝ (Fin m),
        v = ⨆ i, rightScalarMultiple (f i) (lam i) x}) := by
  by_cases hm : m = 0
  · subst m
    simpa [standardSimplex] using (convexFunctionOn_const_top (Set.univ : Set (Fin n → ℝ)))
  · have hm' := Nat.pos_of_ne_zero hm
    let gsup : (Fin (n + m) → ℝ) → EReal :=
      fun z => ⨆ i, rightScalarPerspective (f i) (lamXLinearMap i z)
    have hfiber := convexFunctionOn_inf_fiber_linearMap (projXLinearMap (n := n) (m := m))
      (fun z => extendedIndicator (standardSimplex ℝ (Fin m)) (projLamLinearMap (n := n) z) + gsup z)
      (convexFunctionOn_gind_add_gsup hf hm')
    convert hfiber using 1
    funext x
    rw [← simplexInf_eq_fiberInf gsup (gsup_ne_bot hf hm') x]
    congr 1
    ext v
    constructor <;> rintro ⟨lam, hlam, hv⟩ <;> refine ⟨lam, hlam, ?_⟩
    all_goals
      have hterm (i : Fin m) := perspective_append (f i) x lam i (hlam.1 i)
      simpa only [gsup, hterm] using hv

/-- Interpolating two simplex weights coordinatewise preserves simplex membership. -/
private theorem lam_combo_in_simplex {m : Nat} {lamx lamy : Fin m → ℝ} {t : ℝ}
    (hx : lamx ∈ standardSimplex ℝ (Fin m)) (hy : lamy ∈ standardSimplex ℝ (Fin m))
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (fun i => (1 - t) * lamx i + t * lamy i) ∈ standardSimplex ℝ (Fin m) := by
  exact convex_standardSimplex ℝ (Fin m) hx hy (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)

/-- Strict real upper bounds on two scaled values of a proper convex function
interpolate to a strict upper bound along the corresponding perspective segment. -/
private theorem mul_f_strict_lt_convex_combo {n : Nat} {f : (Fin n → ℝ) → EReal}
    (hf : ProperConvexFunctionOn Set.univ f)
    {x y : Fin n → ℝ} {lamx lamy α β t : ℝ}
    (hx : rightScalarMultiple f lamx x < (α : EReal))
    (hy : rightScalarMultiple f lamy y < (β : EReal))
    (ht0 : 0 < t) (ht1 : t < 1) (hlamx : 0 ≤ lamx) (hlamy : 0 ≤ lamy) :
    rightScalarMultiple f ((1 - t) * lamx + t * lamy) ((1 - t) • x + t • y) <
      ((1 - t : ℝ) : EReal) * (α : EReal) + (t : EReal) * (β : EReal) := by
  have hconv := (perspective_posHomogeneous_convex hf).1.1
  have hz : 0 ≤ (1 - t) * lamx + t * lamy :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht1.le) hlamx) (mul_nonneg ht0.le hlamy)
  have hx' : rightScalarPerspective f (Fin.cons lamx x) < (α : EReal) := by
    simpa [rightScalarPerspective, hlamx] using hx
  have hy' : rightScalarPerspective f (Fin.cons lamy y) < (β : EReal) := by
    simpa [rightScalarPerspective, hlamy] using hy
  have h := (convexFunctionOn_univ_iff_strict_inequality.1 hconv)
    (Fin.cons lamx x) (Fin.cons lamy y) α β t hx' hy' ht0 ht1
  have hpoint :
      (fun i => (1 - t) * x i + t * y i) = (1 - t) • x + t • y := rfl
  simpa [rightScalarPerspective, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz, hpoint] using h

/-- For a finite family of proper convex functions on the whole real coordinate
space, the infimum of the supremum of their right scalar multiples is convex when
the weights range over the simplex and the component points sum to the input. -/
theorem convexFunctionOn_inf_iSup_perspectives_split {n m : Nat}
    {f : Fin m → (Fin n → ℝ) → EReal}
    (hf : ∀ i, ProperConvexFunctionOn Set.univ (f i)) :
    ConvexFunctionOn Set.univ (fun x =>
      sInf {v : EReal | ∃ (lam : Fin m → ℝ) (p : Fin m → (Fin n → ℝ)),
        lam ∈ standardSimplex ℝ (Fin m) ∧ (∑ i, p i) = x ∧
        v = ⨆ i, rightScalarMultiple (f i) (lam i) (p i)}) := by
  by_cases hm : m = 0
  · subst m
    simpa [standardSimplex] using (convexFunctionOn_const_top (Set.univ : Set (Fin n → ℝ)))
  · apply (convexFunctionOn_univ_iff_strict_inequality).2
    intro x y α β t hx hy ht0 ht1
    obtain ⟨vx, hvx, hvx_lt⟩ := sInf_lt_iff.mp hx
    obtain ⟨vy, hvy, hvy_lt⟩ := sInf_lt_iff.mp hy
    rcases hvx with ⟨lamx, px, hlamx, hpx, rfl⟩
    rcases hvy with ⟨lamy, py, hlamy, hpy, rfl⟩
    let lam : Fin m → ℝ := fun i => (1 - t) * lamx i + t * lamy i
    let p : Fin m → (Fin n → ℝ) := fun i => (1 - t) • px i + t • py i
    have hlam : lam ∈ standardSimplex ℝ (Fin m) := lam_combo_in_simplex hlamx hlamy ht0.le ht1.le
    have hp : (∑ i, p i) = (1 - t) • x + t • y := by
      rw [show (∑ i, p i) = _ from sum_components_convex_combo px py t, hpx, hpy]
    refine sInf_lt_iff.mpr ⟨_, ⟨lam, p, hlam, hp, rfl⟩, ?_⟩
    apply iSup_lt_of_forall_lt_fin (Nat.pos_of_ne_zero hm)
    intro i
    exact mul_f_strict_lt_convex_combo (hf i)
      ((le_iSup (fun j => rightScalarMultiple (f j) (lamx j) (px j)) i).trans_lt hvx_lt)
      ((le_iSup (fun j => rightScalarMultiple (f j) (lamy j) (py j)) i).trans_lt hvy_lt)
      ht0 ht1 (hlamx.1 i) (hlamy.1 i)

end ERealFunction

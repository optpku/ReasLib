/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yuhao Jiang, Zaiwen Wen
-/

public import ReasLib.Analysis.Convex.Conjugate.Bilinear
public import ReasLib.Analysis.Convex.EReal
public import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Tactic.Ring

/-!
# Affine minorants from epigraph separation

On a locally convex real space, a point strictly below the epigraph of a
proper lower semicontinuous convex function lies strictly below some global
affine minorant. The slope has finite Fenchel conjugate under the evaluation
pairing. Positivity at the origin also gives a slope in the zero sublevel of
the conjugate. In finite dimension a corresponding separation result applies
to points outside the epigraph closure under the stated normalization and
minorant hypotheses.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 12.
-/

public section

namespace ERealFunction

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- For a proper convex lower semicontinuous function, a real height strictly below the
function at a point is strictly below some global affine minorant there. Restricting a
continuous epigraph separator gives the algebraic slope `xStar`, and the Fenchel conjugate
is finite at that slope. -/
lemma exists_affine_minorant_strict_below [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] {f : E → EReal}
    (hf : IsProperExtendedRealFunction f) (hfconv : IsConvex f) (hf_closed : LowerSemicontinuous f) {x0 : E}
    {μ0 : ℝ} (hμ0 : (μ0 : EReal) < f x0) :
    ∃ (xStar : Module.Dual ℝ E) (β : ℝ),
      (∀ x : E, ((xStar x - β : ℝ) : EReal) ≤ f x) ∧ (μ0 : ℝ) < xStar x0 - β ∧
        fenchelConjugateBilin (LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ)) f xStar < ⊤ := by
  classical
  -- Work with the real epigraph of `f` in `E × ℝ`.
  let epi : Set (E × ℝ) := {p | f p.1 ≤ (p.2 : EReal)}
  have hEpiConvex : Convex ℝ epi := by
    intro p hp q hq a b ha hb hab
    have hp' : f p.1 ≤ (p.2 : EReal) := hp
    have hq' : f q.1 ≤ (q.2 : EReal) := hq
    have hJensen : ∀ ⦃x y : E⦄ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        f (a • x + b • y) ≤ (a : EReal) * f x + (b : EReal) * f y :=
      (isConvex_iff_two_weights f).mp hfconv
    have hfconv' := hJensen (x := p.1) (y := q.1) (a := a) (b := b) ha hb hab
    have haE : (0 : EReal) ≤ (a : EReal) := by simpa [EReal.coe_nonneg] using ha
    have hbE : (0 : EReal) ≤ (b : EReal) := by simpa [EReal.coe_nonneg] using hb
    have hmul_p : (a : EReal) * f p.1 ≤ (a : EReal) * (p.2 : EReal) :=
      mul_le_mul_of_nonneg_left hp' haE
    have hmul_q : (b : EReal) * f q.1 ≤ (b : EReal) * (q.2 : EReal) :=
      mul_le_mul_of_nonneg_left hq' hbE
    have hsum :
        (a : EReal) * f p.1 + (b : EReal) * f q.1 ≤
          (a : EReal) * (p.2 : EReal) + (b : EReal) * (q.2 : EReal) :=
      add_le_add hmul_p hmul_q
    have hfst : (a • p + b • q).1 = a • p.1 + b • q.1 := by rfl
    have hsnd : (a • p + b • q).2 = a • p.2 + b • q.2 := by rfl
    have hle :
        f (a • p.1 + b • q.1) ≤ (a : EReal) * (p.2 : EReal) + (b : EReal) * (q.2 : EReal) :=
      hfconv'.trans hsum
    have hrhs :
        (a : EReal) * (p.2 : EReal) + (b : EReal) * (q.2 : EReal) =
          ((a • p.2 + b • q.2 : ℝ) : EReal) := by
      simp [smul_eq_mul]
    have hle' : f (a • p.1 + b • q.1) ≤ ((a • p.2 + b • q.2 : ℝ) : EReal) :=
      hle.trans_eq hrhs
    have : f ((a • p + b • q).1) ≤ ((a • p + b • q).2 : EReal) := by
      simpa [hfst, hsnd] using hle'
    simpa [epi] using this
  have hEpiClosed : IsClosed epi :=
    (lowerSemicontinuous_iff_isClosed_real_epigraph f).mp hf_closed

  have hx0not : (x0, μ0) ∉ epi := fun h => (not_le_of_gt hμ0) h

  -- Separate the point `(x0, μ0)` from the epigraph.
  obtain ⟨L0, u0, hL0u0, hu0⟩ :=
    geometric_hahn_banach_closed_point (E := E × ℝ) (s := epi) (x := (x0, μ0)) hEpiConvex
      hEpiClosed hx0not

  -- Pick a finite point `x1` of `f` from properness; it will control the vertical coefficients.
  obtain ⟨x1, hx1dom⟩ := hf.effective_domain_nonempty
  set r1 := (f x1).toReal
  have hr1 : f x1 = (r1 : EReal) :=
    (EReal.coe_toReal (ne_of_lt hx1dom) (hf.ne_bot x1)).symm

  -- A separator bounded above on the epigraph must have nonpositive `ℝ`-coefficient.
  have ht_nonpos (L : StrongDual ℝ (E × ℝ)) (u : ℝ) (hLu : ∀ p ∈ epi, L p < u) :
      L ((0 : E), (1 : ℝ)) ≤ 0 := by
    by_contra ht
    have htpos : 0 < L ((0 : E), (1 : ℝ)) := lt_of_not_ge ht
    have hx1mem : (x1, r1) ∈ epi := by
      have : f x1 ≤ (r1 : EReal) := by simp [hr1]
      simpa [epi] using this
    have hbase : L (x1, r1) < u := hLu (x1, r1) hx1mem
    obtain ⟨n : ℕ, hn⟩ :
        ∃ n : ℕ, (u - L (x1, r1)) / L ((0 : E), (1 : ℝ)) < n :=
      exists_nat_gt ((u - L (x1, r1)) / L ((0 : E), (1 : ℝ)))
    have hmul : u - L (x1, r1) < (n : ℝ) * L ((0 : E), (1 : ℝ)) := by
      have : (u - L (x1, r1)) / L ((0 : E), (1 : ℝ)) < (n : ℝ) := by simpa using hn
      exact (div_lt_iff₀ htpos).1 this
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.cast_nonneg n)
    have hx1memn : (x1, r1 + (n : ℝ)) ∈ epi := by
      have : (r1 : EReal) ≤ ((r1 + (n : ℝ) : ℝ) : EReal) :=
        EReal.coe_le_coe (by linarith [hn0])
      have : f x1 ≤ ((r1 + (n : ℝ) : ℝ) : EReal) := by simpa [hr1] using this
      simpa [epi] using this
    have hlt : L (x1, r1 + (n : ℝ)) < u := hLu (x1, r1 + (n : ℝ)) hx1memn
    have hLr :
        L (x1, r1 + (n : ℝ)) =
          L (x1, r1) + (n : ℝ) * L ((0 : E), (1 : ℝ)) := by
      have hr : (x1, r1 + (n : ℝ)) = (x1, r1) + ((0 : E), (n : ℝ)) := by
        ext <;> simp
      have hn : ((0 : E), (n : ℝ)) = (n : ℝ) • ((0 : E), (1 : ℝ)) := by
        ext <;> simp [Prod.smul_mk, smul_eq_mul]
      have h0 : L ((0 : E), (n : ℝ)) = (n : ℝ) * L ((0 : E), (1 : ℝ)) := by
        calc
          L ((0 : E), (n : ℝ)) = L ((n : ℝ) • ((0 : E), (1 : ℝ))) := congrArg L hn
          _ = (n : ℝ) • L ((0 : E), (1 : ℝ)) := by
            simpa using (map_smul L (n : ℝ) ((0 : E), (1 : ℝ)))
          _ = (n : ℝ) * L ((0 : E), (1 : ℝ)) := by simp [smul_eq_mul]
      calc
        L (x1, r1 + (n : ℝ)) = L ((x1, r1) + ((0 : E), (n : ℝ))) := congrArg L hr
        _ = L (x1, r1) + L ((0 : E), (n : ℝ)) := by
          simpa using (map_add L (x1, r1) ((0 : E), (n : ℝ)))
        _ = L (x1, r1) + (n : ℝ) * L ((0 : E), (1 : ℝ)) := by simp [h0]
    have hlt' : L (x1, r1) + (n : ℝ) * L ((0 : E), (1 : ℝ)) < u := by
      simpa [hLr] using hlt
    have hgt' : u < L (x1, r1) + (n : ℝ) * L ((0 : E), (1 : ℝ)) := by
      linarith [hmul]
    exact (not_lt_of_gt hgt') hlt'

  have ht0_le : L0 ((0 : E), (1 : ℝ)) ≤ 0 := ht_nonpos L0 u0 hL0u0

  -- Build a second separator with negative vertical coefficient, then scale it so `g(0,1)=-1`.
  set μ1 : ℝ := r1 - 1
  have hμ1 : (μ1 : EReal) < f x1 := by
    have : (μ1 : ℝ) < r1 := by linarith
    simpa [μ1, hr1] using (EReal.coe_lt_coe this)
  have hx1not : (x1, μ1) ∉ epi := by
    intro hx1mem
    have : f x1 ≤ (μ1 : EReal) := by simpa [epi] using hx1mem
    exact (not_le_of_gt hμ1) this
  obtain ⟨L1, u1, hL1u1, hu1⟩ :=
    geometric_hahn_banach_closed_point (E := E × ℝ) (s := epi) (x := (x1, μ1)) hEpiConvex
      hEpiClosed hx1not
  have ht1_le : L1 ((0 : E), (1 : ℝ)) ≤ 0 := ht_nonpos L1 u1 hL1u1
  have ht1_ne : L1 ((0 : E), (1 : ℝ)) ≠ 0 := by
    intro ht1
    have hx1mem : (x1, r1) ∈ epi := by
      have : f x1 ≤ (r1 : EReal) := by simp [hr1]
      simpa [epi] using this
    have hL1x1r1 : L1 (x1, r1) < u1 := hL1u1 (x1, r1) hx1mem
    have hEq : L1 (x1, μ1) = L1 (x1, r1) := by
      have hr : (x1, μ1) = (x1, r1) + ((0 : E), (μ1 - r1)) := by
        ext <;> simp [μ1, sub_eq_add_neg, add_comm, add_left_comm]
      have hn : ((0 : E), (μ1 - r1)) = (μ1 - r1) • ((0 : E), (1 : ℝ)) := by
        ext <;> simp [Prod.smul_mk, smul_eq_mul]
      have h0 : L1 ((0 : E), (μ1 - r1)) = (μ1 - r1) * L1 ((0 : E), (1 : ℝ)) := by
        calc
          L1 ((0 : E), (μ1 - r1)) = L1 ((μ1 - r1) • ((0 : E), (1 : ℝ))) := congrArg L1 hn
          _ = (μ1 - r1) • L1 ((0 : E), (1 : ℝ)) := by
            simpa using (map_smul L1 (μ1 - r1) ((0 : E), (1 : ℝ)))
          _ = (μ1 - r1) * L1 ((0 : E), (1 : ℝ)) := by simp [smul_eq_mul]
      calc
        L1 (x1, μ1) = L1 ((x1, r1) + ((0 : E), (μ1 - r1))) := congrArg L1 hr
        _ = L1 (x1, r1) + L1 ((0 : E), (μ1 - r1)) := by
          simpa using (map_add L1 (x1, r1) ((0 : E), (μ1 - r1)))
        _ = L1 (x1, r1) + (μ1 - r1) * L1 ((0 : E), (1 : ℝ)) := by simp [h0]
        _ = L1 (x1, r1) := by simp [ht1]
    have : u1 < u1 := lt_trans hu1 (by simpa [hEq] using hL1x1r1)
    exact (lt_irrefl _ this)
  have ht1 : L1 ((0 : E), (1 : ℝ)) < 0 := lt_of_le_of_ne ht1_le ht1_ne

  set a : ℝ := (-1) / L1 ((0 : E), (1 : ℝ))
  have ha_pos : 0 < a := by
    have hnum : (-1 : ℝ) < 0 := by norm_num
    simpa [a] using (div_pos_of_neg_of_neg hnum ht1)
  let g : StrongDual ℝ (E × ℝ) := a • L1
  set M : ℝ := a * u1
  have hg_bound : ∀ p ∈ epi, g p ≤ M := by
    intro p hp
    have : L1 p < u1 := hL1u1 p hp
    have : a * L1 p < a * u1 := mul_lt_mul_of_pos_left this ha_pos
    have : g p < M := by simpa [g, M, smul_eq_mul, mul_assoc] using this
    exact le_of_lt this
  have hg01 : g ((0 : E), (1 : ℝ)) = -1 := by
    have ht1ne : L1 ((0 : E), (1 : ℝ)) ≠ 0 := ht1_ne
    simp [g, a, smul_eq_mul, div_eq_mul_inv, ht1ne]

  -- Perturb `L0` in the direction `g` to ensure a strictly negative vertical coefficient.
  set x0μ : E × ℝ := (x0, μ0)
  have hΔ : 0 < L0 x0μ - u0 := sub_pos.2 hu0
  set denom : ℝ := 2 * (|M - g x0μ| + 1)
  have hdenom_pos : 0 < denom := by
    have : 0 < |M - g x0μ| + 1 := by linarith [abs_nonneg (M - g x0μ)]
    have : 0 < (2 : ℝ) * (|M - g x0μ| + 1) := mul_pos (by norm_num) this
    simpa [denom, mul_assoc] using this
  set ε : ℝ := (L0 x0μ - u0) / denom
  have hε_pos : 0 < ε := div_pos hΔ hdenom_pos
  have hε_nonneg : 0 ≤ ε := le_of_lt hε_pos
  let L : StrongDual ℝ (E × ℝ) := L0 + ε • g
  let u : ℝ := u0 + ε * M

  have hLuEpi : ∀ p ∈ epi, L p < u := by
    intro p hp
    have hL0 : L0 p < u0 := hL0u0 p hp
    have hg : g p ≤ M := hg_bound p hp
    have hgmul : ε * g p ≤ ε * M := mul_le_mul_of_nonneg_left hg hε_nonneg
    have : L0 p + ε * g p < u0 + ε * M := add_lt_add_of_lt_of_le hL0 hgmul
    simpa [L, u, smul_eq_mul, add_assoc, add_left_comm, add_comm] using this

  have hu : u < L x0μ := by
    have habs_lt : |M - g x0μ| < |M - g x0μ| + 1 := by
      linarith [abs_nonneg (M - g x0μ)]
    have hmul_lt : ε * |M - g x0μ| < ε * (|M - g x0μ| + 1) :=
      mul_lt_mul_of_pos_left habs_lt hε_pos
    have hmul_eq : ε * (|M - g x0μ| + 1) = (L0 x0μ - u0) / 2 := by
      have hne : 2 * (|M - g x0μ| + 1) ≠ 0 := by linarith
      calc
        ε * (|M - g x0μ| + 1) = ((L0 x0μ - u0) / denom) * (|M - g x0μ| + 1) := by
          simp [ε]
        _ = (L0 x0μ - u0) / 2 := by
          field_simp [denom, hne]
          ring
    have hmul_abs : ε * |M - g x0μ| < L0 x0μ - u0 := by
      have : (L0 x0μ - u0) / 2 < (L0 x0μ - u0) := by linarith [hΔ]
      exact (hmul_lt.trans_eq hmul_eq).trans this
    have hmul :
        ε * (M - g x0μ) < L0 x0μ - u0 := by
      have hle : ε * (M - g x0μ) ≤ ε * |M - g x0μ| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hε_nonneg
      exact lt_of_le_of_lt hle hmul_abs
    have : u0 + ε * M < L0 x0μ + ε * g x0μ := by
      -- rearrange to `ε*(M - g x0μ) < L0 x0μ - u0`
      linarith [hmul]
    simpa [L, u, smul_eq_mul, add_assoc, add_left_comm, add_comm] using this

  have ht : L ((0 : E), (1 : ℝ)) < 0 := by
    have htle : L ((0 : E), (1 : ℝ)) ≤ -ε := by
      have hL01 :
          L ((0 : E), (1 : ℝ)) =
            L0 ((0 : E), (1 : ℝ)) + ε * g ((0 : E), (1 : ℝ)) := by
        simp [L, smul_eq_mul]
      have hL01' : L ((0 : E), (1 : ℝ)) = L0 ((0 : E), (1 : ℝ)) - ε := by
        calc
          L ((0 : E), (1 : ℝ)) = L0 ((0 : E), (1 : ℝ)) + ε * g ((0 : E), (1 : ℝ)) := hL01
          _ = L0 ((0 : E), (1 : ℝ)) - ε := by simp [hg01, sub_eq_add_neg]
      have hle : L0 ((0 : E), (1 : ℝ)) - ε ≤ -ε := by linarith [ht0_le]
      simpa [hL01'] using hle
    exact lt_of_le_of_lt htle (by linarith [hε_pos])

  -- Decompose `L` into an `E`-part and a vertical coefficient.
  let φ : E →L[ℝ] ℝ := (L : (E × ℝ) →L[ℝ] ℝ).comp (ContinuousLinearMap.inl ℝ E ℝ)
  set t : ℝ := L ((0 : E), (1 : ℝ))
  have ht' : t < 0 := by simpa [t] using ht
  have ht_ne : t ≠ 0 := ne_of_lt ht'

  have hdecomp : ∀ x r, L (x, r) = φ x + t * r := by
    intro x r
    have hr : (x, r) = (x, (0 : ℝ)) + ((0 : E), r) := by
      ext <;> simp
    have h0 : L ((0 : E), r) = r * t := by
      have hr0 : ((0 : E), r) = r • ((0 : E), (1 : ℝ)) := by
        ext <;> simp [Prod.smul_mk, smul_eq_mul]
      calc
        L ((0 : E), r) = L (r • ((0 : E), (1 : ℝ))) := congrArg L hr0
        _ = r • L ((0 : E), (1 : ℝ)) := by simpa using (map_smul L r ((0 : E), (1 : ℝ)))
        _ = r * t := by simp [t, smul_eq_mul]
    calc
      L (x, r) = L ((x, (0 : ℝ)) + ((0 : E), r)) := by
        exact congrArg L hr
      _ = L (x, (0 : ℝ)) + L ((0 : E), r) := by
        simpa using (map_add L (x, (0 : ℝ)) ((0 : E), r))
      _ = φ x + t * r := by
        -- `φ x = L (x,0)` by definition, and `L(0,r) = r*t`.
        simp [φ, h0, t]
        ring

  -- Use the positive constant `c = (-1)/t` to package the affine minorant.
  let c : ℝ := (-1) / t
  have hc_pos : 0 < c := by
    have hnum : (-1 : ℝ) < 0 := by norm_num
    simpa [c] using (div_pos_of_neg_of_neg hnum ht')
  let xStar : Module.Dual ℝ E := c • (φ : E →ₗ[ℝ] ℝ)
  let β : ℝ := c * u

  have hminor : ∀ x : E, ((xStar x - β : ℝ) : EReal) ≤ f x := by
    intro x
    by_cases hx : f x < ⊤
    · have hxDom : x ∈ effective_domain f := hx
      set rx := (f x).toReal
      have hrx : f x = (rx : EReal) :=
        (EReal.coe_toReal (ne_of_lt hxDom) (hf.ne_bot x)).symm
      have hxmem : (x, rx) ∈ epi := by
        have : f x ≤ (rx : EReal) := by simp [hrx]
        simpa [epi] using this
      have hlt : L (x, rx) < u := hLuEpi (x, rx) hxmem
      have hlt' : φ x + t * rx < u := by simpa [hdecomp] using hlt
      have hc_t : c * (-t) = 1 := by
        have htne : t ≠ 0 := ht_ne
        dsimp [c]
        calc
          ((-1 : ℝ) / t) * (-t) = ((-1 : ℝ) * (-t)) / t := by
            simpa using (div_mul_eq_mul_div (-1 : ℝ) t (-t))
          _ = t / t := by simp
          _ = (1 : ℝ) := div_self htne
      have hxStarβ : xStar x - β = c * (φ x - u) := by
        dsimp [xStar, β]
        simp [mul_sub]
      have hφ : φ x - u < (-t) * rx := by linarith [hlt']
      have : c * (φ x - u) < c * ((-t) * rx) := mul_lt_mul_of_pos_left hφ hc_pos
      have : c * (φ x - u) < rx := by
        -- Simplify the right-hand side using `c * (-t) = 1`.
        calc
          c * (φ x - u) < c * ((-t) * rx) := this
          _ = (c * (-t)) * rx := by simp [mul_assoc]
          _ = rx := by simp [hc_t]
      have hxlt : xStar x - β < rx := by simpa [hxStarβ] using this
      have hxle : (xStar x - β) ≤ rx := le_of_lt hxlt
      have hxleE : ((xStar x - β : ℝ) : EReal) ≤ (rx : EReal) := EReal.coe_le_coe hxle
      simpa [hrx] using hxleE
    · have hxTop : f x = ⊤ := by
        -- `¬ f x < ⊤` means `f x = ⊤`.
        simpa [lt_top_iff_ne_top] using hx
      rw [hxTop]
      exact le_top
  have hstrict : (μ0 : ℝ) < xStar x0 - β := by
    have hc_t : c * (-t) = 1 := by
      have htne : t ≠ 0 := ht_ne
      dsimp [c]
      calc
        ((-1 : ℝ) / t) * (-t) = ((-1 : ℝ) * (-t)) / t := by
          simpa using (div_mul_eq_mul_div (-1 : ℝ) t (-t))
        _ = t / t := by simp
        _ = (1 : ℝ) := div_self htne
    have hxStarβ : xStar x0 - β = c * (φ x0 - u) := by
      dsimp [xStar, β]
      simp [mul_sub]
    have hu' : u < L (x0, μ0) := hu
    have hu'' : u < φ x0 + t * μ0 := by simpa [hdecomp] using hu'
    have hφ : (-t) * μ0 < φ x0 - u := by linarith [hu'']
    have : c * ((-t) * μ0) < c * (φ x0 - u) := mul_lt_mul_of_pos_left hφ hc_pos
    have : μ0 < c * (φ x0 - u) := by
      calc
        μ0 = (c * (-t)) * μ0 := by simp [hc_t]
        _ = c * ((-t) * μ0) := by simp [mul_assoc]
        _ < c * (φ x0 - u) := this
    simpa [hxStarβ] using this

  have hxStar_finite :
      fenchelConjugateBilin (LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ)) f xStar < ⊤ := by
    set p : E →ₗ[ℝ] (Module.Dual ℝ E) →ₗ[ℝ] ℝ :=
      (LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ))
    have hle : fenchelConjugateBilin p f xStar ≤ (β : EReal) := by
      rw [fenchelConjugateBilin_apply]
      refine sSup_le ?_
      rintro _ ⟨x, rfl⟩
      have hminor' : ((xStar x : ℝ) : EReal) - (β : EReal) ≤ f x := by
        simpa [EReal.coe_sub] using hminor x
      have hxle : ((xStar x : ℝ) : EReal) ≤ f x + (β : EReal) :=
        (EReal.sub_le_iff_le_add (h₁ := Or.inl (by simp : (β : EReal) ≠ ⊥))
              (h₂ := Or.inl (by simp : (β : EReal) ≠ ⊤))).1 hminor'
      have hxle' : ((xStar x : ℝ) : EReal) ≤ (β : EReal) + f x := by
        simpa [add_comm, add_left_comm, add_assoc] using hxle
      have : ((xStar x : ℝ) : EReal) - f x ≤ (β : EReal) :=
        (EReal.sub_le_iff_le_add (h₁ := Or.inl (hf.ne_bot x)) (h₂ := Or.inr (by simp))).2
          (by simpa [add_comm] using hxle')
      simpa [p, LinearMap.applyₗ_apply_apply] using this
    have hβ : (β : EReal) < ⊤ := by simp
    exact lt_of_le_of_lt hle hβ

  exact ⟨xStar, β, hminor, hstrict, hxStar_finite⟩

/-- For a proper convex lower semicontinuous function, the Fenchel conjugate is finite somewhere. -/
lemma conjugate_domain_nonempty_of_proper_convex_lsc [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {f : E → EReal} (hf : IsProperExtendedRealFunction f) (hfconv : IsConvex f) (hf_closed : LowerSemicontinuous f) :
    (effective_domain (fenchelConjugateBilin (LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ)) f)).Nonempty := by
  obtain ⟨x0, hx0⟩ := hf.effective_domain_nonempty
  set r0 := (f x0).toReal
  have hr0 : f x0 = (r0 : EReal) :=
    (EReal.coe_toReal (ne_of_lt hx0) (hf.ne_bot x0)).symm
  set μ0 : ℝ := r0 - 1
  have hμ0 : (μ0 : EReal) < f x0 := by
    have : (μ0 : ℝ) < r0 := by linarith
    simpa [μ0, hr0] using (EReal.coe_lt_coe this)
  rcases
      exists_affine_minorant_strict_below (E := E) (f := f) hf hfconv hf_closed (x0 := x0)
        (μ0 := μ0) hμ0 with
    ⟨xStar, β, -, -, hxStarFin⟩
  refine ⟨xStar, ?_⟩
  simpa [effective_domain] using hxStarFin

/-- A proper convex lower semicontinuous function on a locally convex real topological
vector space that is strictly positive at the origin has a nonempty conjugate zero
sublevel set under the evaluation pairing. -/
theorem conjugate_zeroSublevel_nonempty [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] {f : E → EReal}
    (hf : IsProperExtendedRealFunction f) (hfconv : IsConvex f)
    (hf_closed : LowerSemicontinuous f) (hf0 : (0 : EReal) < f 0) :
    ({φ : Module.Dual ℝ E |
      fenchelConjugateBilin (LinearMap.applyₗ (R := ℝ) (M := E) (M₂ := ℝ)) f φ ≤ 0} :
      Set (Module.Dual ℝ E)).Nonempty := by
  obtain ⟨φ, β, hminor, hstrict, -⟩ :=
    exists_affine_minorant_strict_below hf hfconv hf_closed (x0 := 0) (μ0 := 0)
      (by simpa only [EReal.coe_zero] using hf0)
  have hβ : β ≤ 0 := neg_nonneg.mp (by simpa only [map_zero, zero_sub] using hstrict.le)
  refine ⟨φ, (fenchelConjugateBilin_le_zero_iff _ f φ).mpr fun x => ?_⟩
  change (φ x : EReal) ≤ f x
  exact (EReal.coe_le_coe_iff.mpr (show φ x ≤ φ x - β by linarith)).trans (hminor x)
/-- If `ψ₁ + c₁` minorizes `k`, then the continuous functional `(x, r) ↦ ψ₁ x - r` is
bounded above by `-c₁` on the closure of the real epigraph. -/
private theorem linearPerturb_le_on_closure_realEpigraph
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [FiniteDimensional ℝ E]
    {k : E → EReal} {ψ₁ : Module.Dual ℝ E} {c₁ : ℝ}
    (hminor : ∀ x, (ψ₁ x : EReal) + (c₁ : EReal) ≤ k x) :
    let epi : Set (E × ℝ) := realEpigraph k
    let g : StrongDual ℝ (E × ℝ) :=
      (ψ₁.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ E ℝ)) -
        (ContinuousLinearMap.snd ℝ E ℝ)
    ∀ p ∈ closure epi, g p ≤ -c₁ := by
  intro epi g p hp
  -- First show the bound on `epi`, then extend it to `closure epi` by continuity.
  have hsubset : epi ⊆ {q : E × ℝ | g q ≤ -c₁} := by
    intro q hq
    rcases q with ⟨x, r⟩
    have hq' : k x ≤ (r : EReal) := hq
    have hleE : (ψ₁ x : EReal) + (c₁ : EReal) ≤ (r : EReal) := (hminor x).trans hq'
    have hleR : ψ₁ x + c₁ ≤ r := by
      have : ((ψ₁ x + c₁ : ℝ) : EReal) ≤ (r : EReal) := by
        simpa [EReal.coe_add] using hleE
      exact (EReal.coe_le_coe_iff.1 this)
    have : ψ₁ x - r ≤ -c₁ := by linarith [hleR]
    have hg' : g (x, r) = ψ₁ x - r := by
      simp [g, LinearMap.coe_toContinuousLinearMap']
    simpa [hg'] using this
  have hclosed : IsClosed {q : E × ℝ | g q ≤ -c₁} := by
    have hcont : Continuous fun q : E × ℝ => g q := by
      simpa using g.continuous
    simpa [Set.preimage, Set.mem_Iic] using (isClosed_Iic.preimage hcont)
  have hcl : closure epi ⊆ {q : E × ℝ | g q ≤ -c₁} := closure_minimal hsubset hclosed
  exact hcl hp

/-- For a proper convex function with value zero at the origin and a global real affine
minorant, a point outside the closure of the real epigraph admits a real affine minorant
whose value at that point strictly exceeds its height. -/
theorem exists_affine_minorant_of_not_mem_closure_realEpigraph
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [FiniteDimensional ℝ E] [LocallyConvexSpace ℝ E]
    {k : E → EReal} (hk : IsProperExtendedRealFunction k) (hkconv : IsConvex k) (hk0 : k 0 = 0)
    (hminor : ∃ (ψ₁ : Module.Dual ℝ E) (c₁ : ℝ), ∀ x, (ψ₁ x : EReal) + (c₁ : EReal) ≤ k x)
    {y : E} {r0 : ℝ} :
    let epi : Set (E × ℝ) := realEpigraph k
    (y, r0) ∉ closure epi →
      ∃ (ψ : Module.Dual ℝ E) (c : ℝ),
        (r0 : EReal) < (ψ y : EReal) + (c : EReal) ∧
          ∀ x, (ψ x : EReal) + (c : EReal) ≤ k x := by
  intro epi hnot
  classical
  -- Work with the closed convex set `C = closure epi`.
  let C : Set (E × ℝ) := closure epi

  -- Convexity of the real epigraph of `k`.
  have hEpiConvex : Convex ℝ epi := by
    intro p hp q hq a b ha hb hab
    have hp' : k p.1 ≤ (p.2 : EReal) := hp
    have hq' : k q.1 ≤ (q.2 : EReal) := hq
    have hweights := (isConvex_iff_two_weights k).mp hkconv
    have hkconv' := hweights (x := p.1) (y := q.1) (a := a) (b := b) ha hb hab
    have haE : (0 : EReal) ≤ (a : EReal) := by simpa [EReal.coe_nonneg] using ha
    have hbE : (0 : EReal) ≤ (b : EReal) := by simpa [EReal.coe_nonneg] using hb
    have hmul_p : (a : EReal) * k p.1 ≤ (a : EReal) * (p.2 : EReal) :=
      mul_le_mul_of_nonneg_left hp' haE
    have hmul_q : (b : EReal) * k q.1 ≤ (b : EReal) * (q.2 : EReal) :=
      mul_le_mul_of_nonneg_left hq' hbE
    have hsum :
        (a : EReal) * k p.1 + (b : EReal) * k q.1 ≤
          (a : EReal) * (p.2 : EReal) + (b : EReal) * (q.2 : EReal) :=
      add_le_add hmul_p hmul_q
    have hfst : (a • p + b • q).1 = a • p.1 + b • q.1 := by rfl
    have hsnd : (a • p + b • q).2 = a • p.2 + b • q.2 := by rfl
    have hle :
        k (a • p.1 + b • q.1) ≤
          (a : EReal) * (p.2 : EReal) + (b : EReal) * (q.2 : EReal) :=
      hkconv'.trans hsum
    have hrhs :
        (a : EReal) * (p.2 : EReal) + (b : EReal) * (q.2 : EReal) =
          ((a • p.2 + b • q.2 : ℝ) : EReal) := by
      simp [smul_eq_mul]
    have hle' : k (a • p.1 + b • q.1) ≤ ((a • p.2 + b • q.2 : ℝ) : EReal) :=
      hle.trans_eq hrhs
    have : k ((a • p + b • q).1) ≤ ((a • p + b • q).2 : EReal) := by
      simpa [hfst, hsnd] using hle'
    exact this

  have hCconv : Convex ℝ C := (hEpiConvex.closure)
  have hCclosed : IsClosed C := isClosed_closure

  -- Separate the point `(y,r0)` from the closed convex set `C`.
  obtain ⟨L0, u0, hL0u0C, hu0⟩ :=
    geometric_hahn_banach_closed_point (E := E × ℝ) (s := C) (x := (y, r0))
      hCconv hCclosed (by simpa [C] using hnot)

  -- Build a perturbation direction that is bounded above on `C` and strictly decreases in the
  -- `ℝ`-coordinate.
  rcases hminor with ⟨ψ₁, c₁, hψ₁⟩
  let M : ℝ := -c₁
  let g : StrongDual ℝ (E × ℝ) :=
    (ψ₁.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ E ℝ)) -
      (ContinuousLinearMap.snd ℝ E ℝ)

  have hgC : ∀ p ∈ C, g p ≤ M := by
    intro p hp
    have : g p ≤ -c₁ := by
      simpa [g, LinearMap.coe_toContinuousLinearMap'] using
        (linearPerturb_le_on_closure_realEpigraph (E := E) (k := k) (ψ₁ := ψ₁) (c₁ := c₁) hψ₁
          p hp)
    simpa [M] using this

  have hg01 : g ((0 : E), (1 : ℝ)) = -1 := by
    simp [g, LinearMap.coe_toContinuousLinearMap']

  -- The vertical ray `(0,μ)` lies in `C`, forcing `L0 (0,1) ≤ 0`.
  have ht0_le : L0 ((0 : E), (1 : ℝ)) ≤ 0 := by
    by_contra ht
    have htpos : 0 < L0 ((0 : E), (1 : ℝ)) := lt_of_not_ge ht
    obtain ⟨n : ℕ, hn⟩ :
        ∃ n : ℕ, (u0 / L0 ((0 : E), (1 : ℝ))) < n :=
      exists_nat_gt (u0 / L0 ((0 : E), (1 : ℝ)))
    have hn_mul : u0 < (n : ℝ) * L0 ((0 : E), (1 : ℝ)) := by
      have htne : L0 ((0 : E), (1 : ℝ)) ≠ 0 := ne_of_gt htpos
      have :
          (u0 / L0 ((0 : E), (1 : ℝ))) * L0 ((0 : E), (1 : ℝ)) <
            (n : ℝ) * L0 ((0 : E), (1 : ℝ)) :=
        (mul_lt_mul_of_pos_right hn htpos)
      simpa [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ htne] using this
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.cast_nonneg n)
    have hmemEpi : ((0 : E), (n : ℝ)) ∈ epi := by
      simp [epi, hk0]
    have hmemC : ((0 : E), (n : ℝ)) ∈ C := subset_closure hmemEpi
    have hlt : L0 ((0 : E), (n : ℝ)) < u0 := hL0u0C ((0 : E), (n : ℝ)) hmemC
    have hL0r : L0 ((0 : E), (n : ℝ)) = (n : ℝ) * L0 ((0 : E), (1 : ℝ)) := by
      have hr : (n : ℝ) • ((0 : E), (1 : ℝ)) = ((0 : E), (n : ℝ)) := by
        ext <;> simp [Prod.smul_mk, smul_eq_mul]
      calc
        L0 ((0 : E), (n : ℝ)) = L0 ((n : ℝ) • ((0 : E), (1 : ℝ))) := by simp [hr]
        _ = (n : ℝ) • L0 ((0 : E), (1 : ℝ)) := by
              simpa using (map_smul L0 (n : ℝ) ((0 : E), (1 : ℝ)))
        _ = (n : ℝ) * L0 ((0 : E), (1 : ℝ)) := by simp [smul_eq_mul]
    have hlt' : (n : ℝ) * L0 ((0 : E), (1 : ℝ)) < u0 := by simpa [hL0r] using hlt
    exact (not_lt_of_gt hn_mul) hlt'

  -- Choose a small positive `ε` so strict separation survives after perturbing by `g`.
  set x0 : E × ℝ := (y, r0)
  have hΔ : 0 < L0 x0 - u0 := sub_pos.2 hu0
  set denom : ℝ := 2 * (|M - g x0| + 1)
  have hdenom_pos : 0 < denom := by
    have : 0 < |M - g x0| + 1 := by linarith [abs_nonneg (M - g x0)]
    have : 0 < (2 : ℝ) * (|M - g x0| + 1) := mul_pos (by norm_num) this
    simpa [denom, mul_assoc] using this
  set ε : ℝ := (L0 x0 - u0) / denom
  have hε_pos : 0 < ε := div_pos hΔ hdenom_pos
  have hε_nonneg : 0 ≤ ε := le_of_lt hε_pos

  let L : StrongDual ℝ (E × ℝ) := L0 + ε • g
  let u : ℝ := u0 + ε * M

  have hLuC : ∀ a ∈ C, L a < u := by
    intro a ha
    have hL0 : L0 a < u0 := hL0u0C a ha
    have hg : g a ≤ M := hgC a ha
    have hgmul : ε * g a ≤ ε * M := mul_le_mul_of_nonneg_left hg hε_nonneg
    have : L0 a + ε * g a < u0 + ε * M := add_lt_add_of_lt_of_le hL0 hgmul
    simpa [L, u] using this

  have hu : u < L x0 := by
    -- First bound the perturbation error by `ε * |M - g x0|`.
    have habs_lt : |M - g x0| < |M - g x0| + 1 := by
      linarith [abs_nonneg (M - g x0)]
    have hmul_lt : ε * |M - g x0| < ε * (|M - g x0| + 1) :=
      mul_lt_mul_of_pos_left habs_lt hε_pos
    have hmul_eq : ε * (|M - g x0| + 1) = (L0 x0 - u0) / 2 := by
      have habs1_ne : |M - g x0| + 1 ≠ 0 := by linarith [abs_nonneg (M - g x0)]
      calc
        ε * (|M - g x0| + 1)
            = ((L0 x0 - u0) / (2 * (|M - g x0| + 1))) * (|M - g x0| + 1) := by
                simp [ε, denom]
        _ = (L0 x0 - u0) / 2 := by
              field_simp [habs1_ne, mul_assoc]
    have hmul_half : ε * |M - g x0| < (L0 x0 - u0) / 2 := by simpa [hmul_eq] using hmul_lt
    have hpos_lower : 0 < (L0 x0 - u0) - ε * |M - g x0| := by
      have : 0 < (L0 x0 - u0) / 2 := by linarith
      linarith
    have hbound :
        (L0 x0 - u0) - ε * |M - g x0| ≤ (L0 x0 - u0) + ε * (g x0 - M) := by
      -- Use `- |a| ≤ a` with `a = g x0 - M = -(M - g x0)`.
      have hnegabs : -|M - g x0| ≤ g x0 - M := by
        have : -( |M - g x0| ) ≤ -(M - g x0) := by
          simpa using (neg_le_neg (le_abs_self (M - g x0)))
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
      have hmul_le : -ε * |M - g x0| ≤ ε * (g x0 - M) := by
        have := mul_le_mul_of_nonneg_left hnegabs hε_nonneg
        simpa [mul_assoc, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
      linarith
    have hsubpos : 0 < (L0 x0 - u0) + ε * (g x0 - M) := lt_of_lt_of_le hpos_lower hbound
    have :
        0 < (L0 x0 + ε * g x0) - (u0 + ε * M) := by
      have : (L0 x0 + ε * g x0) - (u0 + ε * M) = (L0 x0 - u0) + ε * (g x0 - M) := by ring
      simpa [this] using hsubpos
    have : u0 + ε * M < L0 x0 + ε * g x0 := sub_pos.1 this
    simpa [L, u] using this

  -- Decompose `L` into an `E`-part and a scalar coefficient on the `ℝ`-coordinate.
  let φ0 : Module.Dual ℝ E :=
    { toFun := fun x => L (x, (0 : ℝ))
      map_add' := by
        intro x y
        simpa using (map_add L (x, (0 : ℝ)) (y, (0 : ℝ)))
      map_smul' := by
        intro c x
        simpa [Prod.smul_mk, smul_eq_mul] using (map_smul L c (x, (0 : ℝ))) }

  set t : ℝ := L ((0 : E), (1 : ℝ))

  have hL0r : ∀ r : ℝ, L ((0 : E), r) = r * t := by
    intro r
    have hr : (r : ℝ) • ((0 : E), (1 : ℝ)) = ((0 : E), r) := by
      ext <;> simp [Prod.smul_mk, smul_eq_mul]
    calc
      L ((0 : E), r) = L (r • ((0 : E), (1 : ℝ))) := by simp [hr]
      _ = r • L ((0 : E), (1 : ℝ)) := by simpa using (map_smul L r ((0 : E), (1 : ℝ)))
      _ = r * t := by simp [t, smul_eq_mul]

  have hLxr : ∀ x : E, ∀ r : ℝ, L (x, r) = φ0 x + r * t := by
    intro x r
    calc
      L (x, r) = L ((x, (0 : ℝ)) + ((0 : E), r)) := by simp
      _ = L (x, (0 : ℝ)) + L ((0 : E), r) := by
            simpa using (map_add L (x, (0 : ℝ)) ((0 : E), r))
      _ = φ0 x + r * t := by simp [φ0, hL0r]

  -- The perturbation makes the `ℝ`-coefficient strictly negative.
  have ht_lt : t < 0 := by
    have ht0_le' : L0 ((0 : E), (1 : ℝ)) + ε * g ((0 : E), (1 : ℝ)) < 0 := by
      -- `L0(0,1) ≤ 0` and `g(0,1) = -1`.
      have : L0 ((0 : E), (1 : ℝ)) + ε * g ((0 : E), (1 : ℝ)) = L0 ((0 : E), (1 : ℝ)) - ε := by
        simp [hg01, sub_eq_add_neg]
      -- Any positive `ε` makes it strictly negative.
      linarith [ht0_le, hε_pos, this]
    have :
        t = L0 ((0 : E), (1 : ℝ)) + ε * g ((0 : E), (1 : ℝ)) := by
      simp [t, L]
    exact by simpa [this] using ht0_le'

  have htpos : 0 < -t := by linarith [ht_lt]

  -- Normalize the separator to an affine minorant.
  let ψ : Module.Dual ℝ E := (1 / (-t)) • φ0
  let c : ℝ := (-u) / (-t)

  have hψc_eq_div (x : E) : ψ x + c = (φ0 x - u) / (-t) := by
    -- Expand definitions and combine terms with a common denominator.
    have : (ψ x : ℝ) = (φ0 x) / (-t) := by
      have hψx : (ψ x : ℝ) = (1 / (-t)) * φ0 x := by
        simp [ψ, smul_eq_mul]
      calc
        (ψ x : ℝ) = (1 / (-t)) * φ0 x := hψx
        _ = φ0 x * (1 / (-t)) := by rw [mul_comm]
        _ = (φ0 x) / (-t) := by simp [div_eq_mul_inv]
    -- `a/(-t) + (-u)/(-t) = (a-u)/(-t)`.
    calc
      ψ x + c = (φ0 x) / (-t) + (-u) / (-t) := by simp [this, c]
      _ = (φ0 x + (-u)) / (-t) := by simpa using (add_div (φ0 x) (-u) (-t)).symm
      _ = (φ0 x - u) / (-t) := by simp [sub_eq_add_neg]

  have hr0_lt : (r0 : ℝ) < ψ y + c := by
    have hu' : u < φ0 y + r0 * t := by simpa [hLxr] using hu
    have : (r0 : ℝ) * (-t) < φ0 y - u := by
      -- Rearrangement of `u < φ0 y + r0*t`.
      linarith [hu']
    have : (r0 : ℝ) < (φ0 y - u) / (-t) := (lt_div_iff₀ htpos).2 this
    simpa [hψc_eq_div (x := y)] using this

  refine ⟨ψ, c, ?_, ?_⟩
  · -- Cast the real strict inequality to `EReal`.
    simpa [EReal.coe_add] using (EReal.coe_lt_coe_iff.2 hr0_lt)
  · intro x
    by_cases hxTop : k x = ⊤
    · simp [hxTop]
    · let r := (k x).toReal
      have hr : k x = (r : EReal) := (EReal.coe_toReal hxTop (hk.ne_bot x)).symm
      have hxmem : (x, r) ∈ epi := by
        change (x, r) ∈ realEpigraph k
        rw [mem_realEpigraph, hr]
      have hxmemC : (x, r) ∈ C := subset_closure hxmem
      have hL_lt : L (x, r) < u := hLuC (x, r) hxmemC
      have hL_lt' : φ0 x + r * t < u := by simpa [hLxr] using hL_lt
      have : φ0 x - u < r * (-t) := by
        -- Rearrange `φ0 x + r*t < u`.
        linarith [hL_lt']
      have hreal : (φ0 x - u) / (-t) < r := (div_lt_iff₀ htpos).2 this
      have hreal_le : (φ0 x - u) / (-t) ≤ r := le_of_lt hreal
      have hreal_le' : ψ x + c ≤ r := by
        simpa [hψc_eq_div (x := x)] using hreal_le
      have hE : ((ψ x + c : ℝ) : EReal) ≤ (r : EReal) := by
        exact_mod_cast hreal_le'
      -- Rewrite in the required `EReal` form.
      have : (ψ x : EReal) + (c : EReal) ≤ (r : EReal) := by
        simpa [EReal.coe_add] using hE
      simpa [hr] using this


end ERealFunction

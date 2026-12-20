/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Gauge.Closed
public import ReasLib.Analysis.Convex.FunctionClosure
public import ReasLib.Analysis.Convex.NonnegativeRay
public import ReasLib.Analysis.Convex.Homogeneity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Gauge-like convex functions

A gauge-like convex function attains its minimum at the origin, and its finite
sublevels strictly above that minimum are positive dilates of one another. For a
closed proper function of this kind, a base sublevel gives the unit sublevel of a
closed gauge. The function is recovered by composing the gauge with a nondecreasing
convex profile with closed epigraph on the nonnegative ray. The module proves the
converse under the stated profile conditions and shows that positive homogeneity
of degree greater than one implies the gauge-like property.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 15.
-/

public section

open scoped Matrix Pointwise

/-- An extended-real-valued convex function `f : ℝⁿ → (-∞, +∞]` is *gauge-like* if
`f(0) = inf f` and all its sublevel sets `{x | f x ≤ α}` for `f(0) < α < +∞` are proportional, i.e.
each is a positive scalar multiple of any other such sublevel set. -/
@[expose] def IsGaugeLike {n : ℕ} (f : (Fin n → ℝ) → EReal) : Prop :=
  ConvexFunctionOn (S := (Set.univ : Set (Fin n → ℝ))) f ∧
    f 0 = sInf (Set.range f) ∧
      ∀ ⦃α β : EReal⦄,
        f 0 < α → α < ⊤ → f 0 < β → β < ⊤ →
          ∃ t : ℝ, 0 < t ∧ {x | f x ≤ α} = t • {x | f x ≤ β}

/-- Sublevel sets of a gauge-like function are homothetic. -/
lemma sublevel_sets_homothetic_of_IsGaugeLike {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf : IsGaugeLike f) {α β : EReal} (hα0 : f 0 < α) (hαtop : α < ⊤)
    (hβ0 : f 0 < β) (hβtop : β < ⊤) :
    ∃ t : ℝ, 0 < t ∧ {x | f x ≤ α} = t • {x | f x ≤ β} := by
  rcases hf with ⟨_hconv, _hmin, hhom⟩
  exact hhom hα0 hαtop hβ0 hβtop

/-- A function is *gauge-like closed proper convex* if it is gauge-like and is a closed proper
convex `EReal`-valued function on `ℝⁿ` (modeled as `Fin n → ℝ`). -/
@[expose] def IsGaugeLikeClosedProperConvex {n : ℕ} (f : (Fin n → ℝ) → EReal) : Prop :=
  IsGaugeLike f ∧ ERealFunction.ClosedConvexFunction f ∧
    ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f

/-- A gauge-like closed proper convex function has a finite level strictly above `f 0`. -/
lemma IsGaugeLikeClosedProperConvex.exists_real_above_zero_value {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf : IsGaugeLikeClosedProperConvex f) :
    ∃ β : ℝ, f 0 < (β : EReal) ∧ (β : EReal) < ⊤ := by
  obtain ⟨⟨x, μ⟩, hx⟩ := hf.2.2.2.1
  have hxle : f x ≤ (μ : EReal) := (mem_epigraph_univ_iff (f := f)).1 hx
  have hmin : f 0 ≤ f x := hf.1.2.1.trans_le (sInf_le ⟨x, rfl⟩)
  exact EReal.exists_between_coe_real ((hmin.trans hxle).trans_lt (EReal.coe_lt_top μ))

/-- Build a closed gauge from a base sublevel of a gauge-like closed proper convex function. -/
lemma IsGaugeLikeClosedProperConvex.closedGauge_of_sublevel_polar {n : ℕ}
    {f : (Fin n → ℝ) → EReal} {β : ℝ}
    (hf : IsGaugeLikeClosedProperConvex f)
    (hβ0 : f 0 < (β : EReal)) :
    let C : Set (Fin n → ℝ) := {x | f x ≤ (β : EReal)}
    let Cpolar : Set (Fin n → ℝ) := {xStar | ∀ x ∈ C, (x ⬝ᵥ xStar : ℝ) ≤ 1}
    let k : (Fin n → ℝ) → EReal := SupportFunction.coordinate Cpolar
    IsClosedGauge k ∧ {x | k x ≤ (1 : EReal)} = C := by
  obtain ⟨hclosed, hconv⟩ := sublevel_closed_convex_of_closedConvex hf.2.1 β
  exact SupportFunction.coordinate_polar_closedGauge_and_unitSublevel hclosed hconv hβ0.le

/-- Pick a base sublevel and a closed gauge whose unit sublevel matches it. -/
lemma exists_closedGauge_unitSublevel_eq_baseSublevel {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf : IsGaugeLikeClosedProperConvex f) :
    ∃ β : ℝ, f 0 < (β : EReal) ∧ (β : EReal) < ⊤ ∧
      ∃ k : (Fin n → ℝ) → EReal, IsClosedGauge k ∧
        {x | k x ≤ (1 : EReal)} = {x | f x ≤ (β : EReal)} := by
  classical
  rcases IsGaugeLikeClosedProperConvex.exists_real_above_zero_value (f := f) hf with ⟨β, hβ0, hβtop⟩
  set C : Set (Fin n → ℝ) := {x | f x ≤ (β : EReal)}
  set Cpolar : Set (Fin n → ℝ) := {xStar | ∀ x ∈ C, (x ⬝ᵥ xStar : ℝ) ≤ 1}
  set k : (Fin n → ℝ) → EReal := SupportFunction.coordinate Cpolar
  have hk' :
      IsClosedGauge k ∧ {x | k x ≤ (1 : EReal)} = C := by
    simpa [C, Cpolar, k] using
      (IsGaugeLikeClosedProperConvex.closedGauge_of_sublevel_polar (f := f) (β := β)
        hf hβ0)
  refine ⟨β, hβ0, hβtop, k, hk'.1, ?_⟩
  simpa [C] using hk'.2

/-- Levels strictly between `f 0` and `⊤` whose `f`-sublevel contains the `k`-sublevel at `z`. -/
@[expose] def profileSet {n : ℕ} (f k : (Fin n → ℝ) → EReal) (z : EReal) : Set EReal :=
  {α : EReal | f 0 < α ∧ α < ⊤ ∧ {x | k x ≤ z} ⊆ {x | f x ≤ α}}

/-- The admissible sets are antitone in the threshold. -/
lemma profileSet_antitone {n : ℕ} {f k : (Fin n → ℝ) → EReal} {z₁ z₂ : EReal}
    (hz : z₁ ≤ z₂) :
    profileSet f k z₂ ⊆ profileSet f k z₁ := by
  intro α hα
  rcases hα with ⟨h0, htop, hsub⟩
  refine ⟨h0, htop, ?_⟩
  intro x hx
  exact hsub (le_trans hx hz)

/-- The profile infimum is monotone in the threshold. -/
lemma profileFun_mono {n : ℕ} {f k : (Fin n → ℝ) → EReal} :
    Monotone (fun z : EReal => sInf (profileSet f k z)) := by
  intro z₁ z₂ hz
  exact sInf_le_sInf (profileSet_antitone (f := f) (k := k) hz)

/-- The profile infimum with a `⊤` guard is monotone. -/
lemma profileFun_with_top_mono {n : ℕ} {f k : (Fin n → ℝ) → EReal} :
    Monotone (fun z : EReal => if z = ⊤ then ⊤ else sInf (profileSet f k z)) := by
  intro z₁ z₂ hz
  by_cases hz₂ : z₂ = ⊤
  · simp [hz₂]
  · have hz₁ : z₁ ≠ ⊤ := by
      intro hz₁
      apply hz₂
      have : (⊤ : EReal) ≤ z₂ := by simpa [hz₁] using hz
      exact (top_le_iff.mp this)
    have hmono := profileFun_mono (f := f) (k := k)
    simpa [hz₁, hz₂] using (hmono hz)

/-- The profile infimum with a `⊤` guard sends `⊤` to `⊤`. -/
lemma profileFun_with_top_top {n : ℕ} {f k : (Fin n → ℝ) → EReal} :
    (fun z : EReal => if z = ⊤ then ⊤ else sInf (profileSet f k z)) ⊤ = ⊤ := by
  simp

/-- A closed gauge composed with a monotone outer profile is gauge-like closed proper convex
if the profile is convex with closed epigraph on the nonnegative real ray, is finite
at some positive real, strictly increases from zero at some positive real, and sends `⊤` to `⊤`. -/
lemma IsClosedGauge.comp_isGaugeLikeClosedProperConvex {n : ℕ} {k : (Fin n → ℝ) → EReal}
    {g : EReal → EReal} (hk : IsClosedGauge k) (hg_mono : Monotone g)
    (hg_conv : ConvexFunctionOn (S := {t : Fin 1 → ℝ | 0 ≤ t 0}) (fun t => g (t 0 : EReal)))
    (hg_closed :
      IsClosed
        (epigraph (S := {t : Fin 1 → ℝ | 0 ≤ t 0}) (fun t => g (t 0 : EReal))))
    (hg_top : g ⊤ = ⊤)
    (hζ : ∃ ζ : ℝ, 0 < ζ ∧ g (ζ : EReal) ≠ ⊤ ∧ g (ζ : EReal) ≠ ⊥)
    (hstrict : ∃ s : ℝ, 0 < s ∧ g (0 : EReal) < g (s : EReal)) :
    IsGaugeLikeClosedProperConvex (fun x : Fin n → ℝ => g (k x)) := by
  classical
  let f : (Fin n → ℝ) → EReal := fun x => g (k x)
  have hk_gauge : IsGauge k := hk.1
  have h0_ne_bot : g (0 : EReal) ≠ ⊥ :=
    g0_ne_bot_of_convex_closed_and_exists_finite_nonneg (g := g) hg_conv hg_closed hζ
  have h0_ne_top : g (0 : EReal) ≠ ⊤ := by
    rcases hζ with ⟨ζ, hζpos, hζtop, _⟩
    have hle : g (0 : EReal) ≤ g (ζ : EReal) := by
      have hz : (0 : EReal) ≤ (ζ : EReal) := by exact_mod_cast (le_of_lt hζpos)
      exact hg_mono hz
    intro h0top
    have : (⊤ : EReal) ≤ g (ζ : EReal) := by simpa [h0top] using hle
    exact hζtop (top_le_iff.mp this)
  have hnotbot_f :
      ∀ x ∈ (Set.univ : Set (Fin n → ℝ)), f x ≠ ⊥ := by
    intro x hx
    have hk_nonneg : (0 : EReal) ≤ k x := hk_gauge.2.1 x
    exact monotone_ne_bot_of_nonneg (g := g) hg_mono h0_ne_bot (k x) hk_nonneg
  have hnotbot_k :
      ∀ x ∈ (Set.univ : Set (Fin n → ℝ)), k x ≠ ⊥ := by
    intro x hx
    exact IsGauge.ne_bot hk_gauge x
  have hseg_k :
      ∀ x ∈ (Set.univ : Set (Fin n → ℝ)),
        ∀ y ∈ (Set.univ : Set (Fin n → ℝ)),
          ∀ t : ℝ, 0 < t → t < 1 →
            k ((1 - t) • x + t • y) ≤
              ((1 - t : ℝ) : EReal) * k x + ((t : ℝ) : EReal) * k y :=
    (convexFunctionOn_iff_segment_inequality (C := (Set.univ : Set (Fin n → ℝ))) (f := k)
        (hC := convex_univ) (hnotbot := hnotbot_k)).1 hk_gauge.1
  let S : Set (Fin 1 → ℝ) := {t : Fin 1 → ℝ | 0 ≤ t 0}
  have hSconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    have hx0 : 0 ≤ x 0 := hx
    have hy0 : 0 ≤ y 0 := hy
    have hcomb : 0 ≤ a * x 0 + b * y 0 := by nlinarith
    simpa [S, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hcomb
  have hnotbot_g : ∀ t ∈ S, g (t 0 : EReal) ≠ ⊥ := by
    intro t ht
    have ht0 : 0 ≤ t 0 := by simpa [S] using ht
    have hmono_ne_bot := monotone_ne_bot_of_nonneg (g := g) hg_mono h0_ne_bot
    exact hmono_ne_bot (t 0 : EReal) (by exact_mod_cast ht0)
  have hseg_g :
      ∀ x ∈ S, ∀ y ∈ S, ∀ t : ℝ, 0 < t → t < 1 →
        g (((1 - t) • x + t • y) 0 : EReal) ≤
          ((1 - t : ℝ) : EReal) * g (x 0 : EReal) + ((t : ℝ) : EReal) * g (y 0 : EReal) :=
    (convexFunctionOn_iff_segment_inequality (C := S)
        (f := fun t : Fin 1 → ℝ => g (t 0 : EReal)) (hC := hSconv) (hnotbot := hnotbot_g)).1
      hg_conv
  have hseg_f :
      ∀ x ∈ (Set.univ : Set (Fin n → ℝ)),
        ∀ y ∈ (Set.univ : Set (Fin n → ℝ)),
          ∀ t : ℝ, 0 < t → t < 1 →
            f ((1 - t) • x + t • y) ≤
              ((1 - t : ℝ) : EReal) * f x + ((t : ℝ) : EReal) * f y := by
    intro x hx y hy t ht0 ht1
    by_cases hkx_top : k x = ⊤
    · have hfx : f x = ⊤ := by simp [f, hkx_top, hg_top]
      have ht1E : (0 : EReal) < ((1 - t) : EReal) :=
        (EReal.coe_pos).2 (sub_pos.mpr ht1)
      have hmul :
          ((1 - t : ℝ) : EReal) * f x = ⊤ := by
        simpa [hfx] using (EReal.mul_top_of_pos ht1E)
      have hne_bot : ((t : ℝ) : EReal) * f y ≠ ⊥ := by
        by_cases hfy_top : f y = ⊤
        ·
          have ht0E : (0 : EReal) < ((t : ℝ) : EReal) := (EReal.coe_pos).2 ht0
          have htop : ((t : ℝ) : EReal) * f y = ⊤ := by
            simpa [hfy_top] using (EReal.mul_top_of_pos ht0E)
          simp [htop]
        · have hfy_bot : f y ≠ ⊥ := hnotbot_f y (by simp)
          have hfy :
              ((t : ℝ) : EReal) * f y = ((t * (f y).toReal : ℝ) : EReal) := by
            have hfy' : ((f y).toReal : EReal) = f y :=
              EReal.coe_toReal hfy_top hfy_bot
            calc
              ((t : ℝ) : EReal) * f y =
                  ((t : ℝ) : EReal) * ((f y).toReal : EReal) := by
                    simp [hfy']
              _ = ((t * (f y).toReal : ℝ) : EReal) := by
                    simp [EReal.coe_mul]
          simpa [hfy] using (EReal.coe_ne_bot (t * (f y).toReal))
      have htop :
          ((1 - t : ℝ) : EReal) * f x + ((t : ℝ) : EReal) * f y = ⊤ := by
        rw [hmul]
        exact EReal.top_add_of_ne_bot hne_bot
      calc
        f ((1 - t) • x + t • y) ≤ ⊤ := le_top
        _ = ((1 - t : ℝ) : EReal) * f x + ((t : ℝ) : EReal) * f y := by
              simpa using htop.symm
    · by_cases hky_top : k y = ⊤
      · have hfy : f y = ⊤ := by simp [f, hky_top, hg_top]
        have ht0E : (0 : EReal) < ((t : ℝ) : EReal) := (EReal.coe_pos).2 ht0
        have hmul :
            ((t : ℝ) : EReal) * f y = ⊤ := by
          simpa [hfy] using (EReal.mul_top_of_pos ht0E)
        have hne_bot : ((1 - t : ℝ) : EReal) * f x ≠ ⊥ := by
          by_cases hfx_top : f x = ⊤
          ·
            have ht1E : (0 : EReal) < ((1 - t) : EReal) :=
              (EReal.coe_pos).2 (sub_pos.mpr ht1)
            have htop : ((1 - t : ℝ) : EReal) * f x = ⊤ := by
              simpa [hfx_top] using (EReal.mul_top_of_pos ht1E)
            have htop' : (1 - (t : EReal)) * f x = ⊤ := by
              simpa using htop
            simp [htop']
          · have hfx_bot : f x ≠ ⊥ := hnotbot_f x (by simp)
            have hfx :
                ((1 - t : ℝ) : EReal) * f x =
                  (((1 - t) * (f x).toReal : ℝ) : EReal) := by
              have hfx' : ((f x).toReal : EReal) = f x :=
                EReal.coe_toReal hfx_top hfx_bot
              calc
                ((1 - t : ℝ) : EReal) * f x =
                    ((1 - t : ℝ) : EReal) * ((f x).toReal : EReal) := by
                      simp [hfx']
                _ = (((1 - t) * (f x).toReal : ℝ) : EReal) := by
                      simp [EReal.coe_mul]
            have hfx' :
                (1 - (t : EReal)) * f x =
                  (((1 - t) * (f x).toReal : ℝ) : EReal) := by
              simpa using hfx
            intro hbot
            have hbot' : ((1 - t) * (f x).toReal : ℝ) = (⊥ : EReal) := by
              simpa [hfx'] using hbot
            exact (EReal.coe_ne_bot ((1 - t) * (f x).toReal)) hbot'
        have htop :
            ((1 - t : ℝ) : EReal) * f x + ((t : ℝ) : EReal) * f y = ⊤ := by
          rw [hmul]
          simpa [add_comm] using (EReal.top_add_of_ne_bot hne_bot)
        calc
          f ((1 - t) • x + t • y) ≤ ⊤ := le_top
          _ = ((1 - t : ℝ) : EReal) * f x + ((t : ℝ) : EReal) * f y := by
                simpa using htop.symm
      ·
        have hk_ineq := hseg_k x (by simp) y (by simp) t ht0 ht1
        have hmono_ineq :
            g (k ((1 - t) • x + t • y)) ≤
              g (((1 - t : ℝ) : EReal) * k x + ((t : ℝ) : EReal) * k y) := hg_mono hk_ineq
        have hkx_bot : k x ≠ (⊥ : EReal) := IsGauge.ne_bot hk_gauge x
        have hky_bot : k y ≠ (⊥ : EReal) := IsGauge.ne_bot hk_gauge y
        set rx : ℝ := (k x).toReal
        set ry : ℝ := (k y).toReal
        have hkx : k x = (rx : EReal) := by
          simpa [rx] using (EReal.coe_toReal (x := k x) hkx_top hkx_bot).symm
        have hky : k y = (ry : EReal) := by
          simpa [ry] using (EReal.coe_toReal (x := k y) hky_top hky_bot).symm
        have hcomb :
            ((1 - t : ℝ) : EReal) * k x + ((t : ℝ) : EReal) * k y =
              (((1 - t) * rx + t * ry : ℝ) : EReal) := by
          simp [hkx, hky, EReal.coe_mul, EReal.coe_add]
        let tx : Fin 1 → ℝ := fun _ => rx
        let ty : Fin 1 → ℝ := fun _ => ry
        have htx : tx ∈ S := by
          have hkx_nonneg : (0 : EReal) ≤ k x := hk_gauge.2.1 x
          have hkx_nonneg' : (0 : EReal) ≤ (rx : EReal) := by
            simpa [hkx] using hkx_nonneg
          have : 0 ≤ rx := (EReal.coe_le_coe_iff).1 hkx_nonneg'
          simpa [S, tx] using this
        have hty : ty ∈ S := by
          have hky_nonneg : (0 : EReal) ≤ k y := hk_gauge.2.1 y
          have hky_nonneg' : (0 : EReal) ≤ (ry : EReal) := by
            simpa [hky] using hky_nonneg
          have : 0 ≤ ry := (EReal.coe_le_coe_iff).1 hky_nonneg'
          simpa [S, ty] using this
        have hseg_g' := hseg_g tx htx ty hty t ht0 ht1
        have hconv_g' :
            g (((1 - t) * rx + t * ry : ℝ) : EReal) ≤
              ((1 - t : ℝ) : EReal) * g (rx : EReal) + ((t : ℝ) : EReal) * g (ry : EReal) := by
          simpa [tx, ty, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hseg_g'
        have hmono_ineq' :
            f ((1 - t) • x + t • y) ≤ g (((1 - t) * rx + t * ry : ℝ) : EReal) := by
          simpa [f, hkx, hky, hcomb] using hmono_ineq
        have hconv_g'' :
            g (((1 - t) * rx + t * ry : ℝ) : EReal) ≤
              ((1 - t : ℝ) : EReal) * f x + ((t : ℝ) : EReal) * f y := by
          simpa [f, hkx, hky] using hconv_g'
        exact hmono_ineq'.trans hconv_g''
  have hconv_on :
      ConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f := by
    refine (convexFunctionOn_iff_segment_inequality (C := (Set.univ : Set (Fin n → ℝ)))
        (f := f) (hC := convex_univ) (hnotbot := hnotbot_f)).2 ?_
    exact hseg_f
  have hconv : ConvexFunction f := by
    simpa [ConvexFunction] using hconv_on
  have hk0 : k 0 = 0 := hk_gauge.2.2.2
  have h0_le_fx : ∀ x : Fin n → ℝ, f 0 ≤ f x := by
    intro x
    have hk_nonneg : (0 : EReal) ≤ k x := hk_gauge.2.1 x
    have hmono0 : g (0 : EReal) ≤ g (k x) := hg_mono hk_nonneg
    simpa [f, hk0] using hmono0
  have hmin : f 0 = sInf (Set.range f) := by
    apply le_antisymm
    · refine le_sInf ?_
      intro y hy
      rcases hy with ⟨x, rfl⟩
      exact h0_le_fx x
    · exact sInf_le ⟨0, rfl⟩
  have hlsc :
      LowerSemicontinuousOn (fun t : Fin 1 → ℝ => g (t 0 : EReal)) S :=
    lscOn_g_nonneg_of_isClosed_epigraph (g := g) hg_closed
  have hsublevel_real :
      ∀ {α : ℝ}, g (0 : EReal) ≤ (α : EReal) →
        {x | f x ≤ (α : EReal)} =
          {x | k x ≤
            ((sSup {s : ℝ | 0 ≤ s ∧ g (s : EReal) ≤ (α : EReal)} : ℝ) : EReal)} := by
    intro α h0α
    let A : Set ℝ := {s : ℝ | 0 ≤ s ∧ g (s : EReal) ≤ (α : EReal)}
    have hA_bdd : BddAbove A := by
      by_cases hα0 : g (0 : EReal) < (α : EReal)
      ·
        exact
          bddAbove_raySublevel_of_strict (g := g)
            hg_mono hg_conv hstrict hα0
      ·
        have hα_eq : (α : EReal) = g (0 : EReal) :=
          le_antisymm (le_of_not_gt hα0) h0α
        rcases hstrict with ⟨s0, hs0pos, hs0lt⟩
        refine ⟨s0, ?_⟩
        intro s hs
        rcases hs with ⟨hs0, hgs⟩
        by_contra hgt
        have hs0' : (s0 : EReal) ≤ (s : EReal) := by
          exact_mod_cast (le_of_lt (lt_of_not_ge hgt))
        have hmono0 : g (s0 : EReal) ≤ g (s : EReal) := hg_mono hs0'
        have hle : g (s0 : EReal) ≤ (α : EReal) := hmono0.trans hgs
        have hle' : g (s0 : EReal) ≤ g (0 : EReal) := by simpa [hα_eq] using hle
        exact (not_lt_of_ge hle') hs0lt
    have hgr_le :
        g ((sSup A : ℝ) : EReal) ≤ (α : EReal) :=
      g_le_csSup_of_lscOn_nonneg (g := g) hlsc h0α hA_bdd
    ext x
    constructor
    · intro hx
      have hkx_top : k x ≠ (⊤ : EReal) := by
        intro hkx_top
        have : f x = ⊤ := by simp [f, hkx_top, hg_top]
        have htop_le : (⊤ : EReal) ≤ (α : EReal) := by
          have htop_le_fx : (⊤ : EReal) ≤ f x := by
            simp [this]
          exact htop_le_fx.trans hx
        exact (not_top_le_coe α) htop_le
      have hkx_bot : k x ≠ (⊥ : EReal) := IsGauge.ne_bot hk_gauge x
      set r : ℝ := (k x).toReal
      have hkx_coe : (r : EReal) = k x := by
        simpa [r] using (EReal.coe_toReal (x := k x) hkx_top hkx_bot)
      have hr_nonneg : 0 ≤ r := by
        have hk_nonneg : (0 : EReal) ≤ k x := hk_gauge.2.1 x
        have : (0 : EReal) ≤ (r : EReal) := by simpa [hkx_coe] using hk_nonneg
        exact (EReal.coe_le_coe_iff).1 this
      have hgr : g (r : EReal) ≤ (α : EReal) := by
        simpa [f, hkx_coe] using hx
      have hr_mem : r ∈ A := ⟨hr_nonneg, hgr⟩
      have hr_le : r ≤ sSup A := le_csSup hA_bdd hr_mem
      have hr_le' : (r : EReal) ≤ ((sSup A : ℝ) : EReal) := by
        exact_mod_cast hr_le
      simpa [hkx_coe] using hr_le'
    · intro hx
      have hmono1 : g (k x) ≤ g ((sSup A : ℝ) : EReal) := hg_mono hx
      exact hmono1.trans hgr_le
  have hgl : IsGaugeLike f := by
    refine ⟨hconv_on, hmin, ?_⟩
    intro α β hα0 hαtop hβ0 hβtop
    have hα_ne_top : α ≠ ⊤ := ne_of_lt hαtop
    have hβ_ne_top : β ≠ ⊤ := ne_of_lt hβtop
    have hα_ne_bot : α ≠ ⊥ := by
      intro hbot
      rw [hbot] at hα0
      exact (not_lt_bot hα0)
    have hβ_ne_bot : β ≠ ⊥ := by
      intro hbot
      rw [hbot] at hβ0
      exact (not_lt_bot hβ0)
    set αr : ℝ := α.toReal
    set βr : ℝ := β.toReal
    have hα_eq : (αr : EReal) = α := by
      simpa [αr] using (EReal.coe_toReal (x := α) hα_ne_top hα_ne_bot)
    have hβ_eq : (βr : EReal) = β := by
      simpa [βr] using (EReal.coe_toReal (x := β) hβ_ne_top hβ_ne_bot)
    have hα0' : g (0 : EReal) < (αr : EReal) := by
      simpa [f, hk0, hα_eq] using hα0
    have hβ0' : g (0 : EReal) < (βr : EReal) := by
      simpa [f, hk0, hβ_eq] using hβ0
    set Aα : Set ℝ := {s : ℝ | 0 ≤ s ∧ g (s : EReal) ≤ (αr : EReal)}
    set Aβ : Set ℝ := {s : ℝ | 0 ≤ s ∧ g (s : EReal) ≤ (βr : EReal)}
    have hAα_bdd : BddAbove Aα :=
      bddAbove_raySublevel_of_strict (g := g)
        hg_mono hg_conv hstrict hα0'
    have hAβ_bdd : BddAbove Aβ :=
      bddAbove_raySublevel_of_strict (g := g)
        hg_mono hg_conv hstrict hβ0'
    have hα_mem :
        ∃ s : ℝ, 0 < s ∧ g (s : EReal) ≤ (αr : EReal) :=
      exists_pos_mem_raySublevel_of_finite (g := g) hg_conv hζ hα0'
    have hβ_mem :
        ∃ s : ℝ, 0 < s ∧ g (s : EReal) ≤ (βr : EReal) :=
      exists_pos_mem_raySublevel_of_finite (g := g) hg_conv hζ hβ0'
    rcases hα_mem with ⟨sα, hsαpos, hsαle⟩
    rcases hβ_mem with ⟨sβ, hsβpos, hsβle⟩
    have hsα_mem : sα ∈ Aα := ⟨le_of_lt hsαpos, hsαle⟩
    have hsβ_mem : sβ ∈ Aβ := ⟨le_of_lt hsβpos, hsβle⟩
    set rα : ℝ := sSup Aα
    set rβ : ℝ := sSup Aβ
    have hrα_pos : 0 < rα := by
      have hsα_le : sα ≤ rα := le_csSup hAα_bdd hsα_mem
      exact lt_of_lt_of_le hsαpos hsα_le
    have hrβ_pos : 0 < rβ := by
      have hsβ_le : sβ ≤ rβ := le_csSup hAβ_bdd hsβ_mem
      exact lt_of_lt_of_le hsβpos hsβ_le
    have hsubα :
        {x | f x ≤ α} = {x | k x ≤ (rα : EReal)} := by
      have hEq :=
        hsublevel_real (α := αr) (le_of_lt hα0')
      simpa [hα_eq, rα, Aα] using hEq
    have hsubβ :
        {x | f x ≤ β} = {x | k x ≤ (rβ : EReal)} := by
      have hEq :=
        hsublevel_real (α := βr) (le_of_lt hβ0')
      simpa [hβ_eq, rβ, Aβ] using hEq
    refine ⟨rα / rβ, div_pos hrα_pos hrβ_pos, ?_⟩
    have hsubα1 :
        {x | k x ≤ (rα : EReal)} = rα • {x | k x ≤ (1 : EReal)} :=
      sublevel_eq_smul_sublevel_one_of_isGauge (hk := hk_gauge) hrα_pos
    have hsubβ1 :
        {x | k x ≤ (rβ : EReal)} = rβ • {x | k x ≤ (1 : EReal)} :=
      sublevel_eq_smul_sublevel_one_of_isGauge (hk := hk_gauge) hrβ_pos
    have hsubβ1' :
        rβ • {x | k x ≤ (1 : EReal)} = {x | k x ≤ (rβ : EReal)} := by
      simpa using hsubβ1.symm
    have hrβ_ne : rβ ≠ 0 := ne_of_gt hrβ_pos
    calc
      {x | f x ≤ α} = {x | k x ≤ (rα : EReal)} := hsubα
      _ = rα • {x | k x ≤ (1 : EReal)} := hsubα1
      _ = (rα / rβ) • (rβ • {x | k x ≤ (1 : EReal)}) := by
        have hmul : (rα / rβ) * rβ = rα := by field_simp [hrβ_ne]
        simp [smul_smul, hmul]
      _ = (rα / rβ) • {x | k x ≤ (rβ : EReal)} := by
        simp [hsubβ1']
      _ = (rα / rβ) • {x | f x ≤ β} := by
        simp [hsubβ]
  have hk_sub :
      ∀ α : ℝ, IsClosed {x | k x ≤ (α : EReal)} :=
    (lowerSemicontinuous_iff_closed_sublevel_iff_closed_epigraph (f := k)).2.mpr hk.2
  have hsub_f : ∀ α : ℝ, IsClosed {x | f x ≤ (α : EReal)} := by
    intro α
    by_cases hα : (α : EReal) < g (0 : EReal)
    ·
      have hset : {x | f x ≤ (α : EReal)} = (∅ : Set (Fin n → ℝ)) := by
        ext x
        constructor
        · intro hx
          have h0le : g (0 : EReal) ≤ f x := by
            have h0le' : f 0 ≤ f x := h0_le_fx x
            simp [f, hk0] at h0le'
            exact h0le'
          have : g (0 : EReal) ≤ (α : EReal) := h0le.trans hx
          exact (not_lt_of_ge this) hα
        · intro hx
          exact hx.elim
      simp [hset]
    ·
      have h0α : g (0 : EReal) ≤ (α : EReal) := le_of_not_gt hα
      have hEq := hsublevel_real (α := α) h0α
      have hclosed :
          IsClosed {x | k x ≤
            ((sSup {s : ℝ | 0 ≤ s ∧ g (s : EReal) ≤ (α : EReal)} : ℝ) : EReal)} :=
        hk_sub (sSup {s : ℝ | 0 ≤ s ∧ g (s : EReal) ≤ (α : EReal)})
      simpa [hEq] using hclosed
  have hls : LowerSemicontinuous f :=
    (lowerSemicontinuous_iff_isClosed_real_sublevelSets f).mpr hsub_f
  have hclosed : ERealFunction.ClosedConvexFunction f := ⟨hconv, hls⟩
  have hne_epi : Set.Nonempty (epigraph (S := (Set.univ : Set (Fin n → ℝ))) f) := by
    refine ⟨(0, (g (0 : EReal)).toReal), ?_⟩
    have hco : ((g (0 : EReal)).toReal : EReal) = g (0 : EReal) := by
      simpa using (EReal.coe_toReal (x := g (0 : EReal)) h0_ne_top h0_ne_bot)
    have h0 : f 0 ≤ ((g (0 : EReal)).toReal : EReal) := by
      have : f 0 = g (0 : EReal) := by simp [f, hk0]
      simp [this, hco]
    have h0mem : (0 : Fin n → ℝ) ∈ (Set.univ : Set (Fin n → ℝ)) := by simp
    exact ⟨h0mem, h0⟩
  have hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f :=
    ⟨hconv_on, hne_epi, hnotbot_f⟩
  exact ⟨hgl, hclosed, hproper⟩

/-- A function is gauge-like closed proper convex exactly when it has the form `f x = g (k x)`,
where `k` is a closed gauge and `g` is monotone, convex with closed epigraph on the
nonnegative real ray, finite at some positive real, strictly increasing from zero at some
positive real, and satisfies `g ⊤ = ⊤`. -/
theorem isGaugeLikeClosedProperConvex_iff_exists_closedGauge_comp {n : ℕ}
    (f : (Fin n → ℝ) → EReal) :
    IsGaugeLikeClosedProperConvex f ↔
      ∃ (k : (Fin n → ℝ) → EReal) (g : EReal → EReal),
        IsClosedGauge k ∧
          (∃ ζ : ℝ, 0 < ζ ∧ g (ζ : EReal) ≠ ⊤ ∧ g (ζ : EReal) ≠ ⊥) ∧
            (∃ s : ℝ, 0 < s ∧ g (0 : EReal) < g (s : EReal)) ∧
              Monotone g ∧
                ConvexFunctionOn (S := {t : Fin 1 → ℝ | 0 ≤ t 0}) (fun t => g (t 0 : EReal)) ∧
                  IsClosed
                    (epigraph (S := {t : Fin 1 → ℝ | 0 ≤ t 0}) (fun t => g (t 0 : EReal))) ∧
                    g ⊤ = ⊤ ∧
                      f = fun x => g (k x) := by
  classical
  constructor
  · intro hf
    rcases exists_closedGauge_unitSublevel_eq_baseSublevel (f := f) hf with
      ⟨β, hβ0, hβtop, k, hk, hsub⟩
    -- Recover the profile from the scaled sublevels.
    let g : EReal → EReal := fun z => if z = ⊤ then ⊤ else sInf (profileSet f k z)
    have hg_mono : Monotone g := by
      simpa [g] using (profileFun_with_top_mono (f := f) (k := k))
    have hg_top : g ⊤ = ⊤ := by
      simp [g]
    have h1top : (1 : EReal) ≠ ⊤ := by
      exact ne_of_lt (EReal.coe_lt_top (1 : ℝ))
    have hβ_mem : (β : EReal) ∈ profileSet f k (1 : EReal) := by
      refine ⟨hβ0, hβtop, ?_⟩
      intro x hx
      have hx' : x ∈ {x | k x ≤ (1 : EReal)} := hx
      have hx'' : x ∈ {x | f x ≤ (β : EReal)} := by simpa [hsub] using hx'
      exact hx''
    have hg1_le : g (1 : EReal) ≤ (β : EReal) := by
      have hle : sInf (profileSet f k (1 : EReal)) ≤ (β : EReal) := sInf_le hβ_mem
      simpa [g, h1top] using hle
    have h0_ne_bot : f 0 ≠ ⊥ := by
      rcases hf with ⟨_hgl, _hclosed, hproper⟩
      rcases hproper with ⟨_hconv', _hne_epi, hne_bot⟩
      exact hne_bot 0 (by simp)
    have h0_le_g1 : f 0 ≤ g (1 : EReal) := by
      have hle : f 0 ≤ sInf (profileSet f k (1 : EReal)) := by
        refine le_sInf ?_
        intro α hα
        exact le_of_lt hα.1
      simpa [g, h1top] using hle
    have hg1_ne_top : g (1 : EReal) ≠ ⊤ := by
      intro htop
      have hg1_le' := hg1_le
      rw [htop] at hg1_le'
      exact (not_top_le_coe β) hg1_le'
    have hg1_ne_bot : g (1 : EReal) ≠ ⊥ := by
      intro hbot
      have : f 0 ≤ (⊥ : EReal) := by simpa [hbot] using h0_le_g1
      have h0_bot : f 0 = ⊥ := (le_bot_iff.mp this)
      exact h0_ne_bot h0_bot
    have hmin : f 0 = sInf (Set.range f) := (hf.1).2.1
    have h0_le_fx : ∀ x : Fin n → ℝ, f 0 ≤ f x := by
      intro x
      have hx : f x ∈ Set.range f := ⟨x, rfl⟩
      have hle : sInf (Set.range f) ≤ f x := sInf_le hx
      simpa [hmin] using hle
    have hsublevel :
        ∀ {α : EReal}, f 0 < α → α < ⊤ →
          ∃ t : ℝ, 0 < t ∧ {x | f x ≤ α} = {x | k x ≤ (t : EReal)} := by
      intro α hα0 hαtop
      rcases
          sublevel_sets_homothetic_of_IsGaugeLike (f := f) (hf := hf.1) hα0 hαtop hβ0 hβtop with
        ⟨t, ht, hα⟩
      have hsub' : {x | f x ≤ (β : EReal)} = {x | k x ≤ (1 : EReal)} := hsub.symm
      refine ⟨t, ht, ?_⟩
      calc
        {x | f x ≤ α} = t • {x | f x ≤ (β : EReal)} := hα
        _ = t • {x | k x ≤ (1 : EReal)} := by simp [hsub']
        _ = {x | k x ≤ (t : EReal)} := (sublevel_eq_smul_sublevel_one_of_isGauge hk.1 ht).symm
    have hfg : f = fun x => g (k x) := by
      ext x
      by_cases hkx_top : k x = ⊤
      ·
        have hfx_top : f x = ⊤ := by
          by_contra hfx_ne_top
          have hfx_lt_top : f x < ⊤ := lt_of_le_of_ne le_top hfx_ne_top
          rcases exists_between hfx_lt_top with ⟨α, hfx_lt, hα_top⟩
          have h0_lt_α : f 0 < α := lt_of_le_of_lt (h0_le_fx x) hfx_lt
          rcases hsublevel h0_lt_α hα_top with ⟨t, ht, hsubα⟩
          have hxmem : x ∈ {x | f x ≤ α} := by
            have : f x ≤ α := le_of_lt hfx_lt
            simpa using this
          have hxmemk : x ∈ {x | k x ≤ (t : EReal)} := by
            simpa [hsubα] using hxmem
          have hkx_le : k x ≤ (t : EReal) := by simpa using hxmemk
          have hkx_ne : k x ≠ (⊤ : EReal) := by
            intro hkx_top'
            have hkx_le' := hkx_le
            rw [hkx_top'] at hkx_le'
            exact (not_top_le_coe t) hkx_le'
          exact hkx_ne hkx_top
        simp [g, hkx_top, hfx_top]
      ·
        by_cases hfx_top : f x = ⊤
        ·
          have hprofile_empty : profileSet f k (k x) = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr
            intro α hα
            have hxmem : x ∈ {x | k x ≤ k x} := by simp
            have hxmem' : x ∈ {x | f x ≤ α} := hα.2.2 hxmem
            have htop_le : (⊤ : EReal) ≤ α := by simpa [hfx_top] using hxmem'
            have htop_eq : α = ⊤ := top_le_iff.mp htop_le
            have : (⊤ : EReal) < ⊤ := by simpa [htop_eq] using hα.2
            exact (lt_irrefl _ this)
          have hgx_top : g (k x) = ⊤ := by simp [g, hkx_top, hprofile_empty]
          simp [hfx_top, hgx_top]
        ·
          apply le_antisymm
          ·
            have hle : f x ≤ sInf (profileSet f k (k x)) := by
              refine le_sInf ?_
              intro α hα
              have hxmem : x ∈ {x | k x ≤ k x} := by simp
              have hxmem' : x ∈ {x | f x ≤ α} := hα.2.2 hxmem
              exact (show f x ≤ α from hxmem')
            simpa [g, hkx_top] using hle
          ·
            by_contra hgt
            have hlt : f x < g (k x) := lt_of_not_ge hgt
            rcases exists_between hlt with ⟨α, hfx_lt, hα_lt⟩
            have hα_top : α < ⊤ := lt_of_lt_of_le hα_lt le_top
            have h0_lt_α : f 0 < α := lt_of_le_of_lt (h0_le_fx x) hfx_lt
            rcases hsublevel h0_lt_α hα_top with ⟨t, ht, hsubα⟩
            have hxmem : x ∈ {x | f x ≤ α} := by
              have : f x ≤ α := le_of_lt hfx_lt
              simpa using this
            have hxmemk : x ∈ {x | k x ≤ (t : EReal)} := by
              simpa [hsubα] using hxmem
            have hkx_le : k x ≤ (t : EReal) := by simpa using hxmemk
            have hsubset : {y | k y ≤ k x} ⊆ {y | f y ≤ α} := by
              intro y hy
              have hy' : k y ≤ (t : EReal) := le_trans hy hkx_le
              have hy'' : y ∈ {x | k x ≤ (t : EReal)} := by simpa using hy'
              have hy''' : y ∈ {x | f x ≤ α} := by simpa [hsubα] using hy''
              exact hy'''
            have hα_mem : α ∈ profileSet f k (k x) := ⟨h0_lt_α, hα_top, hsubset⟩
            have hle : g (k x) ≤ α := by
              have : sInf (profileSet f k (k x)) ≤ α := sInf_le hα_mem
              simpa [g, hkx_top] using this
            exact (not_lt_of_ge hle) hα_lt
    by_cases hpos : ∃ y : Fin n → ℝ, (0 : EReal) < k y ∧ k y < ⊤
    ·
      have hstrict : ∃ s : ℝ, 0 < s ∧ g (0 : EReal) < g (s : EReal) := by
        rcases exists_unit_level_of_pos_finite (k := k) hk.1 hpos with ⟨y1, hky1⟩
        have hk0 : k 0 = 0 := (hk.1).2.2.2
        have hk2 : k (2 • y1) = (2 : EReal) := by
          have hhom := hk.1.2.2.1 y1 2 (by norm_num)
          rw [hky1, mul_one, ofNat_smul_eq_nsmul] at hhom
          exact hhom
        have hnot_mem : ¬ f (2 • y1) ≤ (β : EReal) := by
          have hk_not : ¬ k (2 • y1) ≤ (1 : EReal) := by
            have hlt : (1 : EReal) < k (2 • y1) := by
              rw [hk2]
              exact (EReal.coe_lt_coe_iff).2 (by norm_num)
            exact not_le_of_gt hlt
          have hk_not' : ¬ (2 • y1) ∈ {x | k x ≤ (1 : EReal)} := by
            simpa [Set.mem_ofPred_eq] using hk_not
          have hk_not'' : ¬ (2 • y1) ∈ {x | f x ≤ (β : EReal)} := by
            simpa [hsub] using hk_not'
          simpa [Set.mem_ofPred_eq] using hk_not''
        have hfx_gt : (β : EReal) < f (2 • y1) := lt_of_not_ge hnot_mem
        have hfg0 : g (0 : EReal) = f 0 := by
          simp [hfg, hk0]
        have hfg2 : g (2 : EReal) = f (2 • y1) := by
          calc
            g (2 : EReal) = g (k (2 • y1)) := by rw [hk2]
            _ = f (2 • y1) := by simp [hfg]
        have hlt : g (0 : EReal) < g (2 : EReal) := by
          have h0lt : f 0 < f (2 • y1) := lt_trans hβ0 hfx_gt
          simpa [hfg0, hfg2] using h0lt
        exact ⟨2, by norm_num, hlt⟩
      refine ⟨k, g, hk, ?_, hstrict, hg_mono, ?_, ?_, hg_top, ?_⟩
      · refine ⟨1, by norm_num, ?_, ?_⟩
        · exact hg1_ne_top
        · exact hg1_ne_bot
      ·
        classical
        -- Convexity of the epigraph on the nonnegative ray.
        by_cases hpos : ∃ y : Fin n → ℝ, (0 : EReal) < k y ∧ k y < ⊤
        · rcases exists_unit_level_of_pos_finite (k := k) hk.1 hpos with ⟨y1, hky1⟩
          have hgy1 : ∀ s : ℝ, 0 ≤ s → g (s : EReal) = f (s • y1) := by
            intro s hs
            have hks : k (s • y1) = (s : EReal) := by
              have hhom := hk.1.2.2.1 y1 s hs
              simpa [hky1] using hhom
            simp [hfg, hks]
          let S : Set (Fin 1 → ℝ) := {t | 0 ≤ t 0}
          have hconvf :
              Convex ℝ (epigraph (S := (Set.univ : Set (Fin n → ℝ))) f) := by
            simpa [ConvexFunctionOn] using (hf.1).1
          have hconv_epi :
              Convex ℝ (epigraph (S := S) (fun t => g (t 0 : EReal))) := by
            intro p hp q hq a b ha hb hab
            have hp' : p.1 ∈ S ∧ g (p.1 0 : EReal) ≤ (p.2 : EReal) := by
              exact hp
            have hq' : q.1 ∈ S ∧ g (q.1 0 : EReal) ≤ (q.2 : EReal) := by
              exact hq
            have hp0 : 0 ≤ p.1 0 := by simpa [S] using hp'.1
            have hq0 : 0 ≤ q.1 0 := by simpa [S] using hq'.1
            have hp_f : f (p.1 0 • y1) ≤ (p.2 : EReal) := by
              have hgy : g (p.1 0 : EReal) = f (p.1 0 • y1) := hgy1 (p.1 0) hp0
              simpa [hgy] using hp'.2
            have hq_f : f (q.1 0 • y1) ≤ (q.2 : EReal) := by
              have hgy : g (q.1 0 : EReal) = f (q.1 0 • y1) := hgy1 (q.1 0) hq0
              simpa [hgy] using hq'.2
            have hp_epi :
                (p.1 0 • y1, p.2) ∈ epigraph (S := (Set.univ : Set (Fin n → ℝ))) f := by
              exact ⟨by exact Set.mem_univ (α := Fin n → ℝ) (p.1 0 • y1), hp_f⟩
            have hq_epi :
                (q.1 0 • y1, q.2) ∈ epigraph (S := (Set.univ : Set (Fin n → ℝ))) f := by
              exact ⟨by exact Set.mem_univ (α := Fin n → ℝ) (q.1 0 • y1), hq_f⟩
            have hcomb :
                (a • (p.1 0 • y1, p.2) + b • (q.1 0 • y1, q.2)) ∈
                  epigraph (S := (Set.univ : Set (Fin n → ℝ))) f :=
              hconvf hp_epi hq_epi ha hb hab
            have hcomb' :
                f (a • (p.1 0 • y1) + b • (q.1 0 • y1)) ≤
                  ((a * p.2 + b * q.2) : EReal) := by
              simpa [smul_add, smul_smul, Prod.smul_mk, smul_eq_mul] using hcomb.2
            have hlin :
                a • (p.1 0 • y1) + b • (q.1 0 • y1) =
                  (a * p.1 0 + b * q.1 0) • y1 := by
              simp [smul_smul, add_smul]
            have hnonneg :
                0 ≤ a * p.1 0 + b * q.1 0 := by
              nlinarith [ha, hb, hp0, hq0]
            have hgy :
                g ((a * p.1 0 + b * q.1 0 : ℝ) : EReal) =
                  f ((a * p.1 0 + b * q.1 0) • y1) := hgy1 _ hnonneg
            have hcomb'' :
                g ((a * p.1 0 + b * q.1 0 : ℝ) : EReal) ≤
                  ((a * p.2 + b * q.2) : EReal) := by
              have hcomb'' :
                  f ((a * p.1 0 + b * q.1 0) • y1) ≤ ((a * p.2 + b * q.2) : EReal) := by
                simpa [hlin] using hcomb'
              simpa using (hgy.symm ▸ hcomb'')
            have hScomb : (a • p + b • q).1 ∈ S := by
              have hnonneg' : 0 ≤ a * p.1 0 + b * q.1 0 := by
                nlinarith [ha, hb, hp0, hq0]
              simpa [S, Prod.smul_mk, smul_eq_mul, Pi.add_apply] using hnonneg'
            have hcomb''' :
                g ((a • p + b • q).1 0 : EReal) ≤ ((a • p + b • q).2 : EReal) := by
              simpa [Prod.smul_mk, smul_eq_mul, Pi.add_apply] using hcomb''
            exact ⟨hScomb, hcomb'''⟩
          simpa [ConvexFunctionOn] using hconv_epi
        ·
          have hdeg : ∀ y : Fin n → ℝ, k y = 0 ∨ k y = ⊤ := by
            intro y
            by_contra h
            have hy0 : (0 : EReal) < k y := by
              have hnonneg : 0 ≤ k y := hk.1.2.1 y
              have hne0 : k y ≠ 0 := by
                intro h0
                exact h (Or.inl h0)
              exact lt_of_le_of_ne hnonneg (Ne.symm hne0)
            have hytop : k y < ⊤ := by
              have hne_top : k y ≠ ⊤ := by
                intro htop
                exact h (Or.inr htop)
              exact lt_of_le_of_ne le_top hne_top
            exact hpos ⟨y, hy0, hytop⟩
          let S : Set (Fin 1 → ℝ) := {t | 0 ≤ t 0}
          have hconst :
              ∀ s : ℝ, 0 ≤ s → g (s : EReal) = g (1 : EReal) := by
            intro s hs
            have hsub :
                {x | k x ≤ (s : EReal)} = {x | k x ≤ (1 : EReal)} := by
              ext x
              rcases hdeg x with hx | hx
              · have hs' : (0 : EReal) ≤ (s : EReal) := by
                  exact_mod_cast hs
                have h1' : (0 : EReal) ≤ (1 : EReal) := by simp
                simp [hx, hs', h1']
              · have hs' : ¬ (⊤ : EReal) ≤ (s : EReal) := not_top_le_coe s
                have h1' : ¬ (⊤ : EReal) ≤ (1 : EReal) := not_top_le_coe 1
                simp [hx, hs', h1']
            have hprof :
                profileSet f k (s : EReal) = profileSet f k (1 : EReal) := by
              ext α
              constructor
              · intro hα
                rcases hα with ⟨h0, htop, hsub'⟩
                refine ⟨h0, htop, ?_⟩
                simpa [hsub] using hsub'
              · intro hα
                rcases hα with ⟨h0, htop, hsub'⟩
                refine ⟨h0, htop, ?_⟩
                simpa [hsub] using hsub'
            have hsne : (s : EReal) ≠ ⊤ := by
              exact ne_of_lt (EReal.coe_lt_top s)
            have h1ne : (1 : EReal) ≠ ⊤ := by
              exact ne_of_lt (EReal.coe_lt_top (1 : ℝ))
            simp [g, hsne, h1ne, hprof]
          let c : EReal := g (1 : EReal)
          have hSconv : Convex ℝ {p : (Fin 1 → ℝ) × ℝ | 0 ≤ p.1 0} := by
            intro p hp q hq a b ha hb hab
            have hp0 : 0 ≤ p.1 0 := by simpa using hp
            have hq0 : 0 ≤ q.1 0 := by simpa using hq
            have hnonneg : 0 ≤ a * p.1 0 + b * q.1 0 := by
              nlinarith [ha, hb, hp0, hq0]
            simpa [Prod.smul_mk, smul_eq_mul, Pi.add_apply] using hnonneg
          have hHconv : Convex ℝ {p : (Fin 1 → ℝ) × ℝ | c ≤ (p.2 : EReal)} := by
            by_cases htop : c = ⊤
            · have hset : {p : (Fin 1 → ℝ) × ℝ | c ≤ (p.2 : EReal)} = ∅ := by
                ext p
                simp [htop]
              simpa [hset] using (convex_empty : Convex ℝ (∅ : Set ((Fin 1 → ℝ) × ℝ)))
            · by_cases hbot : c = ⊥
              · have hset : {p : (Fin 1 → ℝ) × ℝ | c ≤ (p.2 : EReal)} = Set.univ := by
                  ext p
                  simp [hbot]
                simpa [hset] using (convex_univ : Convex ℝ (Set.univ : Set ((Fin 1 → ℝ) × ℝ)))
              · set r : ℝ := c.toReal
                have hco : c = (r : EReal) := by
                  simpa [r] using (EReal.coe_toReal (x := c) htop hbot).symm
                have hset :
                    {p : (Fin 1 → ℝ) × ℝ | c ≤ (p.2 : EReal)} =
                      {p : (Fin 1 → ℝ) × ℝ | r ≤ p.2} := by
                  ext p
                  simp [hco]
                have hconv : Convex ℝ {p : (Fin 1 → ℝ) × ℝ | r ≤ p.2} := by
                  intro p hp q hq a b ha hb hab
                  have hp2 : r ≤ p.2 := by simpa using hp
                  have hq2 : r ≤ q.2 := by simpa using hq
                  have hle : r ≤ a * p.2 + b * q.2 := by
                    have hr : a * r + b * r = r := by
                      calc
                        a * r + b * r = (a + b) * r := by ring
                        _ = r := by simp [hab]
                    have hle0 : r ≤ a * r + b * r := by
                      simp [hr]
                    have hle1 : a * r ≤ a * p.2 := by nlinarith [hp2, ha]
                    have hle2 : b * r ≤ b * q.2 := by nlinarith [hq2, hb]
                    have hle' : a * r + b * r ≤ a * p.2 + b * q.2 := by nlinarith [hle1, hle2]
                    exact hle0.trans hle'
                  simpa [Prod.smul_mk, smul_eq_mul, Pi.add_apply] using hle
                simpa [hset] using hconv
          have hset :
              epigraph (S := S) (fun t => g (t 0 : EReal)) =
                {p : (Fin 1 → ℝ) × ℝ | 0 ≤ p.1 0} ∩
                  {p : (Fin 1 → ℝ) × ℝ | c ≤ (p.2 : EReal)} := by
            ext p
            constructor
            · intro hp
              have hp' : p.1 ∈ S ∧ g (p.1 0 : EReal) ≤ (p.2 : EReal) := by
                exact hp
              have hp0 : 0 ≤ p.1 0 := by simpa [S] using hp'.1
              have hgy : g (p.1 0 : EReal) = c := by simpa [c] using hconst _ hp0
              exact ⟨by simpa using hp0, by simpa [hgy] using hp'.2⟩
            · rintro ⟨hp0, hpμ⟩
              have hp0' : p.1 ∈ S := by simpa [S] using hp0
              have hgy : g (p.1 0 : EReal) = c := by simpa [c] using hconst _ hp0
              exact ⟨hp0', by simpa [hgy] using hpμ⟩
          have hconv_epi :
              Convex ℝ (epigraph (S := S) (fun t => g (t 0 : EReal))) := by
            simpa [hset] using hSconv.inter hHconv
          simpa [ConvexFunctionOn] using hconv_epi
      ·
        classical
        -- Closedness of the epigraph on the nonnegative ray.
        by_cases hpos : ∃ y : Fin n → ℝ, (0 : EReal) < k y ∧ k y < ⊤
        · rcases exists_unit_level_of_pos_finite (k := k) hk.1 hpos with ⟨y1, hky1⟩
          have hgy1 : ∀ s : ℝ, 0 ≤ s → g (s : EReal) = f (s • y1) := by
            intro s hs
            have hks : k (s • y1) = (s : EReal) := by
              have hhom := hk.1.2.2.1 y1 s hs
              simpa [hky1] using hhom
            simp [hfg, hks]
          let S : Set (Fin 1 → ℝ) := {t | 0 ≤ t 0}
          have hsub : ∀ α : ℝ, IsClosed {x | f x ≤ (α : EReal)} :=
            (lowerSemicontinuous_iff_isClosed_real_sublevelSets f).mp hf.2.1.2
          have hclosed_epi_f :
              IsClosed (epigraph (S := (Set.univ : Set (Fin n → ℝ))) f) :=
            closed_epigraph_of_closed_sublevel (f := f) hsub
          -- Define the ray map.
          let rayMap : (Fin 1 → ℝ) × ℝ →ₗ[ℝ] (Fin n → ℝ) × ℝ :=
            { toFun := fun p => ((p.1 0) • y1, p.2)
              map_add' := by
                intro p q
                ext i <;> simp [Pi.add_apply, smul_eq_mul, add_mul]
              map_smul' := by
                intro c p
                ext i <;> simp [smul_smul, mul_comm, mul_left_comm] }
          have hcont : Continuous rayMap :=
            LinearMap.continuous_of_finiteDimensional (f := rayMap)
          have hpre :
              rayMap ⁻¹' (epigraph (S := (Set.univ : Set (Fin n → ℝ))) f) =
                {p : (Fin 1 → ℝ) × ℝ | f ((p.1 0) • y1) ≤ (p.2 : EReal)} := by
            ext p
            constructor
            · intro hp
              exact hp.2
            · intro hp
              have hp0 : (rayMap p).1 ∈ (Set.univ : Set (Fin n → ℝ)) := by
                simp
              exact ⟨hp0, hp⟩
          have hclosed_pre :
              IsClosed {p : (Fin 1 → ℝ) × ℝ | f ((p.1 0) • y1) ≤ (p.2 : EReal)} := by
            have hpre' :
                {p : (Fin 1 → ℝ) × ℝ | f ((p.1 0) • y1) ≤ (p.2 : EReal)} =
                  rayMap ⁻¹' (epigraph (S := (Set.univ : Set (Fin n → ℝ))) f) := by
              simp [hpre]
            simpa [hpre'] using hclosed_epi_f.preimage hcont
          have hSclosed : IsClosed {p : (Fin 1 → ℝ) × ℝ | 0 ≤ p.1 0} := by
            have hcont' : Continuous fun p : (Fin 1 → ℝ) × ℝ => p.1 0 := by
              exact (continuous_apply (0 : Fin 1)).comp continuous_fst
            simpa [Set.preimage] using (isClosed_Ici (a := (0 : ℝ))).preimage hcont'
          have hclosed :
              IsClosed (epigraph (S := S) (fun t => g (t 0 : EReal))) := by
            have hset :
                epigraph (S := S) (fun t => g (t 0 : EReal)) =
                  {p : (Fin 1 → ℝ) × ℝ | 0 ≤ p.1 0} ∩
                    {p : (Fin 1 → ℝ) × ℝ | f ((p.1 0) • y1) ≤ (p.2 : EReal)} := by
              ext p
              constructor
              · intro hp
                have hp' : p.1 ∈ S ∧ g (p.1 0 : EReal) ≤ (p.2 : EReal) := by
                  exact hp
                have hp0 : 0 ≤ p.1 0 := by simpa [S] using hp'.1
                have hgy : g (p.1 0 : EReal) = f ((p.1 0) • y1) := hgy1 _ hp0
                exact ⟨by simpa using hp0, by simpa [hgy] using hp'.2⟩
              · rintro ⟨hp0, hp_f⟩
                have hp0' : p.1 ∈ S := by simpa [S] using hp0
                have hgy : g (p.1 0 : EReal) = f ((p.1 0) • y1) := hgy1 _ hp0
                exact ⟨hp0', by simpa [hgy] using hp_f⟩
            simpa [hset] using hSclosed.inter hclosed_pre
          simpa [S] using hclosed
        ·
          -- Degenerate case: the epigraph is closed because `g` is constant on `ℝ≥0`.
          have hdeg : ∀ y : Fin n → ℝ, k y = 0 ∨ k y = ⊤ := by
            intro y
            by_contra h
            have hy0 : (0 : EReal) < k y := by
              have hnonneg : 0 ≤ k y := hk.1.2.1 y
              have hne0 : k y ≠ 0 := by
                intro h0
                exact h (Or.inl h0)
              exact lt_of_le_of_ne hnonneg (Ne.symm hne0)
            have hytop : k y < ⊤ := by
              have hne_top : k y ≠ ⊤ := by
                intro htop
                exact h (Or.inr htop)
              exact lt_of_le_of_ne le_top hne_top
            exact hpos ⟨y, hy0, hytop⟩
          let S : Set (Fin 1 → ℝ) := {t | 0 ≤ t 0}
          have hconst :
              ∀ s : ℝ, 0 ≤ s → g (s : EReal) = g (1 : EReal) := by
            intro s hs
            have hsub :
                {x | k x ≤ (s : EReal)} = {x | k x ≤ (1 : EReal)} := by
              ext x
              rcases hdeg x with hx | hx
              · have hs' : (0 : EReal) ≤ (s : EReal) := by
                  exact_mod_cast hs
                have h1' : (0 : EReal) ≤ (1 : EReal) := by simp
                simp [hx, hs', h1']
              · have hs' : ¬ (⊤ : EReal) ≤ (s : EReal) := not_top_le_coe s
                have h1' : ¬ (⊤ : EReal) ≤ (1 : EReal) := not_top_le_coe 1
                simp [hx, hs', h1']
            have hprof :
                profileSet f k (s : EReal) = profileSet f k (1 : EReal) := by
              ext α
              constructor
              · intro hα
                rcases hα with ⟨h0, htop, hsub'⟩
                refine ⟨h0, htop, ?_⟩
                simpa [hsub] using hsub'
              · intro hα
                rcases hα with ⟨h0, htop, hsub'⟩
                refine ⟨h0, htop, ?_⟩
                simpa [hsub] using hsub'
            have hsne : (s : EReal) ≠ ⊤ := by
              exact ne_of_lt (EReal.coe_lt_top s)
            have h1ne : (1 : EReal) ≠ ⊤ := by
              exact ne_of_lt (EReal.coe_lt_top (1 : ℝ))
            simp [g, hsne, h1ne, hprof]
          have hconst0 : g (0 : EReal) = g (1 : EReal) := by
            have hsub :
                {x | k x ≤ (0 : EReal)} = {x | k x ≤ (1 : EReal)} := by
              ext x
              rcases hdeg x with hx | hx
              · simp [hx]
              · have h0' : ¬ (⊤ : EReal) ≤ (0 : EReal) := by
                  simp
                have h1' : ¬ (⊤ : EReal) ≤ (1 : EReal) := not_top_le_coe 1
                simp [hx, h0', h1']
            have hprof :
                profileSet f k (0 : EReal) = profileSet f k (1 : EReal) := by
              ext α
              constructor
              · intro hα
                rcases hα with ⟨h0, htop, hsub'⟩
                refine ⟨h0, htop, ?_⟩
                simpa [hsub] using hsub'
              · intro hα
                rcases hα with ⟨h0, htop, hsub'⟩
                refine ⟨h0, htop, ?_⟩
                simpa [hsub] using hsub'
            have h0ne : (0 : EReal) ≠ ⊤ := by
              exact ne_of_lt (EReal.coe_lt_top (0 : ℝ))
            have h1ne : (1 : EReal) ≠ ⊤ := by
              exact ne_of_lt (EReal.coe_lt_top (1 : ℝ))
            simp [g, h0ne, h1ne, hprof]
          have hclosed :
              IsClosed (epigraph (S := S) (fun t => g (t 0 : EReal))) := by
            have hSclosed : IsClosed {p : (Fin 1 → ℝ) × ℝ | 0 ≤ p.1 0} := by
              have hcont' : Continuous fun p : (Fin 1 → ℝ) × ℝ => p.1 0 := by
                exact (continuous_apply (0 : Fin 1)).comp continuous_fst
              simpa [Set.preimage] using (isClosed_Ici (a := (0 : ℝ))).preimage hcont'
            have hmuclosed :
                IsClosed {p : (Fin 1 → ℝ) × ℝ | g (1 : EReal) ≤ (p.2 : EReal)} := by
              have hcont' : Continuous fun p : (Fin 1 → ℝ) × ℝ => p.2 := continuous_snd
              by_cases htop : g (1 : EReal) = ⊤
              · have hset : {p : (Fin 1 → ℝ) × ℝ | g (1 : EReal) ≤ (p.2 : EReal)} = ∅ := by
                  ext p
                  simp [htop]
                simp [hset]
              · by_cases hbot : g (1 : EReal) = ⊥
                · have hset :
                      {p : (Fin 1 → ℝ) × ℝ | g (1 : EReal) ≤ (p.2 : EReal)} = Set.univ := by
                    ext p
                    simp [hbot]
                  simp [hset]
                · set r : ℝ := (g (1 : EReal)).toReal
                  have hco : g (1 : EReal) = (r : EReal) := by
                    simpa [r] using (EReal.coe_toReal (x := g (1 : EReal)) htop hbot).symm
                  have hset :
                      {p : (Fin 1 → ℝ) × ℝ | g (1 : EReal) ≤ (p.2 : EReal)} =
                        {p : (Fin 1 → ℝ) × ℝ | r ≤ p.2} := by
                    ext p
                    simp [hco]
                  simpa [hset] using (isClosed_le continuous_const hcont')
            have hset :
                epigraph (S := S) (fun t => g (t 0 : EReal)) =
                  {p : (Fin 1 → ℝ) × ℝ | 0 ≤ p.1 0} ∩
                    {p : (Fin 1 → ℝ) × ℝ | g (1 : EReal) ≤ (p.2 : EReal)} := by
              ext p
              constructor
              · intro hp
                have hp' : p.1 ∈ S ∧ g (p.1 0 : EReal) ≤ (p.2 : EReal) := by
                  exact hp
                have hp0 : 0 ≤ p.1 0 := by simpa [S] using hp'.1
                have hgy : g (p.1 0 : EReal) = g (1 : EReal) := hconst _ hp0
                exact ⟨by simpa using hp0, by simpa [hgy] using hp'.2⟩
              · rintro ⟨hp0, hpμ⟩
                have hp0' : p.1 ∈ S := by simpa [S] using hp0
                have hgy : g (p.1 0 : EReal) = g (1 : EReal) := hconst _ hp0
                exact ⟨hp0', by simpa [hgy] using hpμ⟩
            simpa [hset] using hSclosed.inter hmuclosed
          simpa [S] using hclosed
      · exact hfg
    ·
      -- Degenerate case: no positive finite values of `k`.
      have hdeg : ∀ y : Fin n → ℝ, k y = 0 ∨ k y = ⊤ := by
        intro y
        by_contra h
        have hy0 : (0 : EReal) < k y := by
          have hnonneg : 0 ≤ k y := hk.1.2.1 y
          have hne0 : k y ≠ 0 := by
            intro h0
            exact h (Or.inl h0)
          exact lt_of_le_of_ne hnonneg (Ne.symm hne0)
        have hytop : k y < ⊤ := by
          have hne_top : k y ≠ ⊤ := by
            intro htop
            exact h (Or.inr htop)
          exact lt_of_le_of_ne le_top hne_top
        exact hpos ⟨y, hy0, hytop⟩
      have hk0 : k 0 = 0 := (hk.1).2.2.2
      have hc_eq : g (0 : EReal) = f 0 := by
        simp [hfg, hk0]
      have hc_ne_top : g (0 : EReal) ≠ ⊤ := by
        have h0lt : f 0 < ⊤ := lt_of_lt_of_le hβ0 le_top
        simpa [hc_eq] using (ne_of_lt h0lt)
      have hc_ne_bot : g (0 : EReal) ≠ ⊥ := by
        simpa [hc_eq] using h0_ne_bot
      let g' : EReal → EReal := fun z =>
        if z = ⊤ then ⊤ else if z ≤ (1 : EReal) then g (0 : EReal) else ⊤
      have hg'_mono : Monotone g' := by
        intro z1 z2 hz
        by_cases hz2 : z2 = ⊤
        · simp [g', hz2]
        ·
          have hz1 : z1 ≠ ⊤ := by
            intro hz1
            apply hz2
            have : (⊤ : EReal) ≤ z2 := by simpa [hz1] using hz
            exact (top_le_iff.mp this)
          by_cases hz2le : z2 ≤ (1 : EReal)
          · have hz1le : z1 ≤ (1 : EReal) := le_trans hz hz2le
            simp [g', hz1, hz2, hz1le, hz2le]
          · simp [g', hz1, hz2, hz2le]
      have hg'_top : g' ⊤ = ⊤ := by
        simp [g']
      have hζ' : ∃ ζ : ℝ, 0 < ζ ∧ g' (ζ : EReal) ≠ ⊤ ∧ g' (ζ : EReal) ≠ ⊥ := by
        refine ⟨1, by norm_num, ?_, ?_⟩
        · simp [g', h1top, hc_ne_top]
        · simp [g', h1top, hc_ne_bot]
      have hstrict' : ∃ s : ℝ, 0 < s ∧ g' (0 : EReal) < g' (s : EReal) := by
        refine ⟨2, by norm_num, ?_⟩
        have h0 : g' (0 : EReal) = g (0 : EReal) := by
          simp [g']
        have h2 : g' ((2 : ℝ) : EReal) = ⊤ := by
          have hlt : (1 : EReal) < ((2 : ℝ) : EReal) := by
            exact_mod_cast (by norm_num : (1 : ℝ) < (2 : ℝ))
          have hnot : ¬ ((2 : ℝ) : EReal) ≤ (1 : EReal) := not_le_of_gt hlt
          simp [g', hnot]
        have hlt : g (0 : EReal) < ⊤ := by
          have h0lt : f 0 < ⊤ := lt_of_lt_of_le hβ0 le_top
          simpa [hc_eq] using h0lt
        simpa [h0, h2] using hlt
      have hfg' : f = fun x => g' (k x) := by
        ext x
        rcases hdeg x with hx | hx
        · have hx' : f x = g (0 : EReal) := by
            simp [hfg, hx]
          simpa [g', hx, hc_eq] using hx'
        · have hx' : f x = g ⊤ := by
            simp [hfg, hx]
          simp [g', hx, hg_top, hx']
      let S : Set (Fin 1 → ℝ) := {t | 0 ≤ t 0}
      have hSconv : Convex ℝ S := by
        intro x hx y hy a b ha hb hab
        have hx0 : 0 ≤ x 0 := hx
        have hy0 : 0 ≤ y 0 := hy
        have hcomb : 0 ≤ a * x 0 + b * y 0 := by
          nlinarith [ha, hb, hx0, hy0]
        simpa [S, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hcomb
      have hnotbot : ∀ t ∈ S, g' (t 0 : EReal) ≠ ⊥ := by
        intro t ht
        by_cases ht1 : t 0 ≤ 1
        ·
          have ht1' : (t 0 : EReal) ≤ (1 : EReal) := by exact_mod_cast ht1
          simp [g', ht1', hc_ne_bot]
        ·
          have ht1lt : (1 : EReal) < (t 0 : EReal) := by
            exact_mod_cast (lt_of_not_ge ht1)
          have ht1' : ¬ (t 0 : EReal) ≤ (1 : EReal) := not_le_of_gt ht1lt
          simp [g', ht1']
      have hg'_conv :
          ConvexFunctionOn (S := S) (fun t => g' (t 0 : EReal)) := by
        refine
          (convexFunctionOn_iff_segment_inequality (C := S)
            (f := fun t : Fin 1 → ℝ => g' (t 0 : EReal))
            (hC := hSconv) (hnotbot := hnotbot)).2 ?_
        intro x hx y hy t ht0 ht1
        have ht0' : 0 ≤ t := le_of_lt ht0
        have ht1' : 0 ≤ 1 - t := by linarith
        by_cases hx1 : x 0 ≤ 1
        · by_cases hy1 : y 0 ≤ 1
          ·
            have hcomb : (1 - t) * x 0 + t * y 0 ≤ 1 := by
              nlinarith [hx1, hy1, ht0', ht1']
            have hcomb' :
                ((1 - t) * x 0 + t * y 0 : EReal) ≤ (1 : EReal) := by
              exact_mod_cast hcomb
            have hcomb_top :
                ((1 - t) * x 0 + t * y 0 : EReal) ≠ ⊤ := by
              exact EReal.coe_ne_top _
            have hL :
                g' (((1 - t) • x + t • y) 0 : EReal) = g (0 : EReal) := by
              simp [g', hcomb', hcomb_top, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have hx1' : (x 0 : EReal) ≤ (1 : EReal) := by exact_mod_cast hx1
            have hy1' : (y 0 : EReal) ≤ (1 : EReal) := by exact_mod_cast hy1
            have hx0_top : (x 0 : EReal) ≠ ⊤ := by exact EReal.coe_ne_top _
            have hy0_top : (y 0 : EReal) ≠ ⊤ := by exact EReal.coe_ne_top _
            have hxg : g' (x 0 : EReal) = g (0 : EReal) := by
              simp [g', hx0_top, hx1']
            have hyg : g' (y 0 : EReal) = g (0 : EReal) := by
              simp [g', hy0_top, hy1']
            set r : ℝ := (g (0 : EReal)).toReal
            have hc : g (0 : EReal) = (r : EReal) := by
              simpa [r] using
                (EReal.coe_toReal (x := g (0 : EReal)) hc_ne_top hc_ne_bot).symm
            have hsum :
                ((1 - t : ℝ) : EReal) * g (0 : EReal) +
                  ((t : ℝ) : EReal) * g (0 : EReal) = g (0 : EReal) := by
              have hsum' : (1 - t) * r + t * r = r := by ring
              have hsum'' :
                  ((1 - t : ℝ) : EReal) * (r : EReal) +
                    ((t : ℝ) : EReal) * (r : EReal) = (r : EReal) := by
                exact_mod_cast hsum'
              simpa [hc] using hsum''
            calc
              g' (((1 - t) • x + t • y) 0 : EReal) = g (0 : EReal) := hL
              _ ≤ ((1 - t : ℝ) : EReal) * g (0 : EReal) +
                    ((t : ℝ) : EReal) * g (0 : EReal) := by
                exact le_of_eq hsum.symm
              _ = ((1 - t : ℝ) : EReal) * g' (x 0 : EReal) +
                    ((t : ℝ) : EReal) * g' (y 0 : EReal) := by
                simp [hxg, hyg]
          ·
            have hy1lt : (1 : EReal) < (y 0 : EReal) := by
              exact_mod_cast (lt_of_not_ge hy1)
            have hy1' : ¬ (y 0 : EReal) ≤ (1 : EReal) := not_le_of_gt hy1lt
            have hyg : g' (y 0 : EReal) = ⊤ := by
              simp [g', hy1']
            have hR :
                ((1 - t : ℝ) : EReal) * g' (x 0 : EReal) +
                  ((t : ℝ) : EReal) * g' (y 0 : EReal) = ⊤ := by
              have ht0' : (0 : EReal) < ((t : ℝ) : EReal) := by
                exact_mod_cast ht0
              have hmul_top : ((t : ℝ) : EReal) * (⊤ : EReal) = ⊤ := by
                simpa using (EReal.mul_top_of_pos ht0')
              have hx1' : (x 0 : EReal) ≤ (1 : EReal) := by exact_mod_cast hx1
              have hx0_top : (x 0 : EReal) ≠ ⊤ := by exact EReal.coe_ne_top _
              have hxg : g' (x 0 : EReal) = g (0 : EReal) := by
                simp [g', hx0_top, hx1']
              set r : ℝ := (g (0 : EReal)).toReal
              have hc : g (0 : EReal) = (r : EReal) := by
                simpa [r] using
                  (EReal.coe_toReal (x := g (0 : EReal)) hc_ne_top hc_ne_bot).symm
              have hx_term_ne_bot :
                  ((1 - t : ℝ) : EReal) * g' (x 0 : EReal) ≠ ⊥ := by
                have hx_term_eq :
                    ((1 - t : ℝ) : EReal) * g' (x 0 : EReal) =
                      (((1 - t) * r : ℝ) : EReal) := by
                  calc
                    ((1 - t : ℝ) : EReal) * g' (x 0 : EReal) =
                        ((1 - t : ℝ) : EReal) * g (0 : EReal) := by
                      simp [hxg]
                    _ = ((1 - t : ℝ) : EReal) * (r : EReal) := by
                      simp [hc]
                    _ = (((1 - t) * r : ℝ) : EReal) := by
                      simp [EReal.coe_mul]
                simpa [hx_term_eq.symm] using (EReal.coe_ne_bot ((1 - t) * r))
              calc
                ((1 - t : ℝ) : EReal) * g' (x 0 : EReal) +
                    ((t : ℝ) : EReal) * g' (y 0 : EReal) =
                    ((1 - t : ℝ) : EReal) * g' (x 0 : EReal) + ⊤ := by
                  simp [hyg, hmul_top]
                _ = ⊤ := by
                  simpa using (EReal.add_top_of_ne_bot hx_term_ne_bot)
            rw [hR]
            exact le_top
        ·
          have hx1lt : (1 : EReal) < (x 0 : EReal) := by
            exact_mod_cast (lt_of_not_ge hx1)
          have hx1' : ¬ (x 0 : EReal) ≤ (1 : EReal) := not_le_of_gt hx1lt
          have hxg : g' (x 0 : EReal) = ⊤ := by
            simp [g', hx1']
          have ht1pos : 0 < 1 - t := by linarith
          have hR :
              ((1 - t : ℝ) : EReal) * g' (x 0 : EReal) +
                ((t : ℝ) : EReal) * g' (y 0 : EReal) = ⊤ := by
            have ht1' : (0 : EReal) < ((1 - t : ℝ) : EReal) := by
              exact_mod_cast ht1pos
            have hmul_top : ((1 - t : ℝ) : EReal) * (⊤ : EReal) = ⊤ := by
              simpa using (EReal.mul_top_of_pos ht1')
            by_cases hy1 : y 0 ≤ 1
            ·
              have hy1' : (y 0 : EReal) ≤ (1 : EReal) := by exact_mod_cast hy1
              have hy0_top : (y 0 : EReal) ≠ ⊤ := by exact EReal.coe_ne_top _
              have hyg : g' (y 0 : EReal) = g (0 : EReal) := by
                simp [g', hy0_top, hy1']
              set r : ℝ := (g (0 : EReal)).toReal
              have hc : g (0 : EReal) = (r : EReal) := by
                simpa [r] using
                  (EReal.coe_toReal (x := g (0 : EReal)) hc_ne_top hc_ne_bot).symm
              have hy_term_ne_bot :
                  ((t : ℝ) : EReal) * g' (y 0 : EReal) ≠ ⊥ := by
                have hy_term_eq :
                    ((t : ℝ) : EReal) * g' (y 0 : EReal) = ((t * r : ℝ) : EReal) := by
                  calc
                    ((t : ℝ) : EReal) * g' (y 0 : EReal) =
                        ((t : ℝ) : EReal) * g (0 : EReal) := by
                      simp [hyg]
                    _ = ((t : ℝ) : EReal) * (r : EReal) := by
                      simp [hc]
                    _ = ((t * r : ℝ) : EReal) := by
                      simp [EReal.coe_mul]
                simpa [hy_term_eq.symm] using (EReal.coe_ne_bot (t * r))
              calc
                ((1 - t : ℝ) : EReal) * g' (x 0 : EReal) +
                    ((t : ℝ) : EReal) * g' (y 0 : EReal) =
                    ((1 - t : ℝ) : EReal) * ⊤ +
                      ((t : ℝ) : EReal) * g' (y 0 : EReal) := by
                  rw [hxg]
                _ = ⊤ + ((t : ℝ) : EReal) * g' (y 0 : EReal) := by
                  rw [hmul_top]
                _ = ⊤ := by
                  simpa using (EReal.top_add_of_ne_bot hy_term_ne_bot)
            ·
              have hy1lt : (1 : EReal) < (y 0 : EReal) := by
                exact_mod_cast (lt_of_not_ge hy1)
              have hy1' : ¬ (y 0 : EReal) ≤ (1 : EReal) := not_le_of_gt hy1lt
              have hyg : g' (y 0 : EReal) = ⊤ := by
                simp [g', hy1']
              have ht0' : (0 : EReal) < ((t : ℝ) : EReal) := by
                exact_mod_cast ht0
              have hmul_top' : ((t : ℝ) : EReal) * (⊤ : EReal) = ⊤ := by
                simpa using (EReal.mul_top_of_pos ht0')
              calc
                ((1 - t : ℝ) : EReal) * g' (x 0 : EReal) +
                    ((t : ℝ) : EReal) * g' (y 0 : EReal) =
                    ((1 - t : ℝ) : EReal) * ⊤ + ((t : ℝ) : EReal) * ⊤ := by
                  rw [hxg, hyg]
                _ = ⊤ + ⊤ := by
                  rw [hmul_top, hmul_top']
                _ = ⊤ := by simp
          rw [hR]
          exact le_top
      have hg'_closed :
          IsClosed (epigraph (S := S) (fun t => g' (t 0 : EReal))) := by
        have hSclosed : IsClosed {p : (Fin 1 → ℝ) × ℝ | 0 ≤ p.1 0} := by
          have hcont' : Continuous fun p : (Fin 1 → ℝ) × ℝ => p.1 0 := by
            exact (continuous_apply (0 : Fin 1)).comp continuous_fst
          simpa [Set.preimage] using (isClosed_Ici (a := (0 : ℝ))).preimage hcont'
        have hSclosed1 : IsClosed {p : (Fin 1 → ℝ) × ℝ | p.1 0 ≤ (1 : ℝ)} := by
          have hcont' : Continuous fun p : (Fin 1 → ℝ) × ℝ => p.1 0 := by
            exact (continuous_apply (0 : Fin 1)).comp continuous_fst
          simpa [Set.preimage] using (isClosed_Iic (a := (1 : ℝ))).preimage hcont'
        set r : ℝ := (g (0 : EReal)).toReal
        have hc : g (0 : EReal) = (r : EReal) := by
          simpa [r] using
            (EReal.coe_toReal (x := g (0 : EReal)) hc_ne_top hc_ne_bot).symm
        have hmuclosed :
            IsClosed {p : (Fin 1 → ℝ) × ℝ | g (0 : EReal) ≤ (p.2 : EReal)} := by
          have hset :
              {p : (Fin 1 → ℝ) × ℝ | g (0 : EReal) ≤ (p.2 : EReal)} =
                {p : (Fin 1 → ℝ) × ℝ | r ≤ p.2} := by
            ext p
            simp [hc]
          have hcont' : Continuous fun p : (Fin 1 → ℝ) × ℝ => p.2 := continuous_snd
          simpa [hset] using (isClosed_le continuous_const hcont')
        have hset :
            epigraph (S := S) (fun t => g' (t 0 : EReal)) =
              {p : (Fin 1 → ℝ) × ℝ | 0 ≤ p.1 0} ∩
                {p : (Fin 1 → ℝ) × ℝ | p.1 0 ≤ (1 : ℝ)} ∩
                  {p : (Fin 1 → ℝ) × ℝ | g (0 : EReal) ≤ (p.2 : EReal)} := by
          ext p
          constructor
          · intro hp
            have hp' : p.1 ∈ S ∧ g' (p.1 0 : EReal) ≤ (p.2 : EReal) := by
              exact hp
            have hp0 : 0 ≤ p.1 0 := by simpa [S] using hp'.1
            have hp1 : p.1 0 ≤ 1 := by
              by_contra hp1
              have hp1lt : (1 : EReal) < (p.1 0 : EReal) := by
                exact_mod_cast (lt_of_not_ge hp1)
              have hp1' : ¬ (p.1 0 : EReal) ≤ (1 : EReal) := not_le_of_gt hp1lt
              have htop : g' (p.1 0 : EReal) = ⊤ := by
                simp [g', hp1']
              have : ¬ g' (p.1 0 : EReal) ≤ (p.2 : EReal) := by
                simp [htop]
              exact this hp'.2
            have hp1' : (p.1 0 : EReal) ≤ (1 : EReal) := by exact_mod_cast hp1
            have hgc : g' (p.1 0 : EReal) = g (0 : EReal) := by
              simp [g', hp1']
            have hmu : g (0 : EReal) ≤ (p.2 : EReal) := by
              simpa [hgc] using hp'.2
            exact ⟨⟨by simpa using hp0, by simpa using hp1⟩, hmu⟩
          · rintro ⟨⟨hp0, hp1⟩, hmu⟩
            have hp0' : p.1 ∈ S := by simpa [S] using hp0
            have hp1' : (p.1 0 : EReal) ≤ (1 : EReal) := by exact_mod_cast hp1
            have hgc : g' (p.1 0 : EReal) = g (0 : EReal) := by
              simp [g', hp1']
            have hmu' : g' (p.1 0 : EReal) ≤ (p.2 : EReal) := by
              simpa [hgc] using hmu
            exact ⟨hp0', hmu'⟩
        simpa [hset, Set.inter_assoc] using hSclosed.inter (hSclosed1.inter hmuclosed)
      exact ⟨k, g', hk, hζ', hstrict', hg'_mono, hg'_conv, hg'_closed, hg'_top, hfg'⟩
  · rintro ⟨k, g, hk, hζ, hstrict, hmono, hconv, hclosed, htop, hfg⟩
    rcases hζ with ⟨ζ, hζpos, hζtop, hζbot⟩
    have h0_ne_bot : g (0 : EReal) ≠ ⊥ :=
      g0_ne_bot_of_convex_closed_and_exists_finite_nonneg (g := g)
        hconv hclosed ⟨ζ, hζpos, hζtop, hζbot⟩
    have h0_ne_top : g (0 : EReal) ≠ ⊤ := by
      have hle : g (0 : EReal) ≤ g (ζ : EReal) := by
        have hz : (0 : EReal) ≤ (ζ : EReal) := by exact_mod_cast (le_of_lt hζpos)
        exact hmono hz
      intro h0top
      have : (⊤ : EReal) ≤ g (ζ : EReal) := by simpa [h0top] using hle
      exact hζtop (top_le_iff.mp this)
    have hnotbot : ∀ x : Fin n → ℝ, g (k x) ≠ ⊥ := by
      intro x
      exact monotone_ne_bot_of_nonneg (g := g) hmono h0_ne_bot (k x) ((hk.1).2.1 x)
    have hne_epi : Set.Nonempty (epigraph (S := (Set.univ : Set (Fin n → ℝ))) f) := by
      refine ⟨(0, (g (0 : EReal)).toReal), ?_⟩
      have hco : ((g (0 : EReal)).toReal : EReal) = g (0 : EReal) := by
        simpa using (EReal.coe_toReal (x := g (0 : EReal)) h0_ne_top h0_ne_bot)
      have hk0 : k 0 = 0 := (hk.1).2.2.2
      have h0 : f 0 ≤ ((g (0 : EReal)).toReal : EReal) := by
        have : f 0 = g (0 : EReal) := by simp [hfg, hk0]
        simp [this, hco]
      have h0mem : (0 : Fin n → ℝ) ∈ (Set.univ : Set (Fin n → ℝ)) := by
        simp
      exact ⟨h0mem, h0⟩
    have hk0 : k 0 = 0 := (hk.1).2.2.2
    have h0_le_fx : ∀ x : Fin n → ℝ, f 0 ≤ f x := by
      intro x
      have hk_nonneg : (0 : EReal) ≤ k x := (hk.1).2.1 x
      have hmono0 : g (0 : EReal) ≤ g (k x) := hmono hk_nonneg
      simpa [hfg, hk0] using hmono0
    have hmin : f 0 = sInf (Set.range f) := by
      apply le_antisymm
      · refine le_sInf ?_
        intro y hy
        rcases hy with ⟨x, rfl⟩
        exact h0_le_fx x
      · exact sInf_le ⟨0, rfl⟩
    have hcomp :
        IsGaugeLikeClosedProperConvex (fun x : Fin n → ℝ => g (k x)) :=
      IsClosedGauge.comp_isGaugeLikeClosedProperConvex (n := n) (k := k) (g := g) hk hmono
        hconv hclosed htop ⟨ζ, hζpos, hζtop, hζbot⟩ hstrict
    simpa [hfg] using hcomp

/-- If the unit sublevel of a gauge `k` equals the `1 / p` sublevel of a positively
homogeneous function `f` of degree `p > 0`, the `r` sublevel of `k` equals the
`(1 / p) * Real.rpow r p` sublevel of `f` for every `r > 0`. -/
lemma sublevel_closedGauge_eq_sublevel_f_pow {n : ℕ} {p : ℝ} {f : (Fin n → ℝ) → EReal}
    {k : (Fin n → ℝ) → EReal} (hp : 0 < p)
    (hf_hom : PositivelyHomogeneousOfDegree (n := n) p f) (hk : IsGauge k)
    (hunit : {x | k x ≤ (1 : EReal)} = {x | f x ≤ ((1 / p : ℝ) : EReal)}) :
    ∀ {r : ℝ}, 0 < r →
      {x | k x ≤ (r : EReal)} =
        {x | f x ≤ (((1 / p : ℝ) * Real.rpow r p) : ℝ)} := by
  classical
  intro r hr
  have hk_smul :
      {x | k x ≤ (r : EReal)} = r • {x | k x ≤ (1 : EReal)} :=
    sublevel_eq_smul_sublevel_one_of_isGauge hk hr
  set αr : ℝ := (1 / p) * Real.rpow r p
  set βr : ℝ := 1 / p
  have hβpos : 0 < βr := one_div_pos.mpr hp
  have hαpos : 0 < αr := by
    have hrpow_pos : 0 < Real.rpow r p := Real.rpow_pos_of_pos hr p
    nlinarith [hβpos, hrpow_pos]
  have hsub_f :
      {x | f x ≤ (αr : EReal)} =
        (Real.rpow (αr / βr) (1 / p)) • {x | f x ≤ (βr : EReal)} := by
    simpa [αr, βr] using
      (sublevel_eq_smul_sublevel_of_posHomogeneous (f := f) (p := p) (hp := hp) hf_hom hαpos hβpos)
  have hsub_f' :
      (Real.rpow (αr / βr) (1 / p)) • {x | f x ≤ (βr : EReal)} =
        {x | f x ≤ (αr : EReal)} := by
    simpa using hsub_f.symm
  have hratio : αr / βr = Real.rpow r p := by
    have hβne : βr ≠ 0 := by
      have : (0 : ℝ) < p := hp
      exact one_div_ne_zero (ne_of_gt this)
    calc
      αr / βr = ((1 / p) * Real.rpow r p) / (1 / p) := by simp [αr, βr]
      _ = Real.rpow r p := by field_simp [hβne]
  have ht : Real.rpow (αr / βr) (1 / p) = r := by
    have hr_nonneg : 0 ≤ r := le_of_lt hr
    have hpne : p ≠ 0 := ne_of_gt hp
    have : Real.rpow (Real.rpow r p) (1 / p) = r := by
      simpa [one_div] using (Real.rpow_rpow_inv hr_nonneg hpne)
    simpa [hratio] using this
  calc
    {x | k x ≤ (r : EReal)} = r • {x | k x ≤ (1 : EReal)} := hk_smul
    _ = r • {x | f x ≤ (βr : EReal)} := by
      simpa [βr] using congrArg (fun s => r • s) hunit
    _ = (Real.rpow (αr / βr) (1 / p)) • {x | f x ≤ (βr : EReal)} := by
      rw [ht.symm]
    _ = {x | f x ≤ (αr : EReal)} := hsub_f'
    _ = {x | f x ≤ (((1 / p : ℝ) * Real.rpow r p) : ℝ)} := by
      simp [αr]

open scoped Topology
open Filter

/-- A closed proper convex function that is positively homogeneous of degree `p > 1`
is finite at the origin. -/
lemma f0_ne_top_of_closedProperConvex_posHomogeneous {n : ℕ} {p : ℝ}
    {f : (Fin n → ℝ) → EReal} (hp : 1 < p)
    (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hf_hom : PositivelyHomogeneousOfDegree (n := n) p f) :
    f 0 ≠ ⊤ := by
  classical
  rcases hf_proper with ⟨_hconv, hne_epi, hne_bot⟩
  rcases hne_epi with ⟨⟨x0, μ⟩, hx0⟩
  have hx0_le : f x0 ≤ (μ : EReal) := (mem_epigraph_univ_iff (f := f)).1 hx0
  have hx0_ne_top : f x0 ≠ ⊤ := by
    intro htop
    have hx0_le' := hx0_le
    simp [htop] at hx0_le'
  have hx0_ne_bot : f x0 ≠ ⊥ := hne_bot x0 (by simp)
  set r0 : ℝ := (f x0).toReal
  have hr0 : (r0 : EReal) = f x0 := by
    simpa [r0] using (EReal.coe_toReal (x := f x0) hx0_ne_top hx0_ne_bot)
  -- pick a positive scaling so that the value is below 1
  by_cases hr0_nonpos : r0 ≤ 0
  ·
    have h0le1 : f 0 ≤ (1 : EReal) := by
      have hsub_closed : IsClosed {x | f x ≤ (1 : EReal)} :=
        (sublevel_closed_convex_of_closedConvex (f := f) (α := (1 : ℝ)) hf_closed).1
      let seq : ℕ → Fin n → ℝ := fun m => ((1 / (m + 1 : ℕ) : ℝ)) • x0
      have hseq_tendsto : Tendsto seq Filter.atTop (𝓝 (0 : Fin n → ℝ)) := by
        have hscalar :
            Tendsto (fun m : ℕ => (1 / (m + 1 : ℕ) : ℝ)) Filter.atTop (𝓝 (0 : ℝ)) := by
          simpa [Nat.cast_add, Nat.cast_one, add_comm, add_left_comm, add_assoc] using
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa [seq] using
          (Filter.Tendsto.smul_const (f := fun m : ℕ => (1 / (m + 1 : ℕ) : ℝ)) (a := x0)
            hscalar)
      have hseq_mem : ∀ m, f (seq m) ≤ (1 : EReal) := by
        intro m
        have htpos : 0 < (1 / (m + 1 : ℕ) : ℝ) := by
          exact one_div_pos.mpr (by exact_mod_cast (Nat.succ_pos m))
        have hhom :
            f (seq m) =
              ((Real.rpow (1 / (m + 1 : ℕ) : ℝ) p : ℝ) : EReal) * f x0 := by
          simpa [seq] using hf_hom x0 (1 / (m + 1 : ℕ) : ℝ) htpos
        have hr0_le : (r0 : EReal) ≤ (0 : EReal) := by exact_mod_cast hr0_nonpos
        have hmul_le :
            ((Real.rpow (1 / (m + 1 : ℕ) : ℝ) p : ℝ) : EReal) * (r0 : EReal) ≤
              ((Real.rpow (1 / (m + 1 : ℕ) : ℝ) p : ℝ) : EReal) * (0 : EReal) := by
          refine mul_le_mul_of_nonneg_left hr0_le ?_
          exact_mod_cast (le_of_lt (Real.rpow_pos_of_pos htpos p))
        have hmul_zero :
            ((Real.rpow (1 / (m + 1 : ℕ) : ℝ) p : ℝ) : EReal) * (0 : EReal) = (0 : EReal) := by
          simp
        have hle0 :
            ((Real.rpow (1 / (m + 1 : ℕ) : ℝ) p : ℝ) : EReal) * (r0 : EReal) ≤ (0 : EReal) := by
          simpa [hmul_zero] using hmul_le
        have hle1 :
            ((Real.rpow (1 / (m + 1 : ℕ) : ℝ) p : ℝ) : EReal) * (r0 : EReal) ≤ (1 : EReal) :=
          hle0.trans (by simp)
        simpa [hhom, hr0] using hle1
      have hmem_closure :
          (0 : Fin n → ℝ) ∈ closure {x | f x ≤ (1 : EReal)} := by
        refine mem_closure_of_tendsto hseq_tendsto ?_
        exact Eventually.of_forall hseq_mem
      have hmem :
          (0 : Fin n → ℝ) ∈ {x | f x ≤ (1 : EReal)} := by
        simpa [hsub_closed.closure_eq] using hmem_closure
      simpa using hmem
    intro htop
    have : (⊤ : EReal) ≤ (1 : EReal) := by simpa [htop] using h0le1
    exact (not_top_le_coe 1) this
  ·
    have hr0_pos : 0 < r0 := lt_of_not_ge hr0_nonpos
    have hsub_closed : IsClosed {x | f x ≤ (1 : EReal)} :=
      (sublevel_closed_convex_of_closedConvex (f := f) (α := (1 : ℝ)) hf_closed).1
    let t0 : ℝ := 1 / (r0 + 1)
    have ht0_pos : 0 < t0 := by
      have : 0 < r0 + 1 := by linarith
      exact one_div_pos.mpr this
    have ht0_le_one : t0 ≤ 1 := by
      have hpos : (0 : ℝ) < 1 := by norm_num
      have hle : (1 : ℝ) ≤ r0 + 1 := by linarith
      simpa [t0] using (one_div_le_one_div_of_le hpos hle)
    set y0 : Fin n → ℝ := t0 • x0
    have hy0_le1 : f y0 ≤ (1 : EReal) := by
      have hhom :
          f y0 = ((Real.rpow t0 p : ℝ) : EReal) * f x0 := by
        simpa [y0] using hf_hom x0 t0 ht0_pos
      have hpow_le : Real.rpow t0 p ≤ t0 := by
        have hp' : (1 : ℝ) ≤ p := le_of_lt hp
        have := Real.rpow_le_rpow_of_exponent_ge (x := t0) (y := p) (z := 1) ht0_pos ht0_le_one hp'
        simpa using this
      have hmul_le_real :
          Real.rpow t0 p * r0 ≤ t0 * r0 := by
        exact mul_le_mul_of_nonneg_right hpow_le (le_of_lt hr0_pos)
      have hmul_le :
          ((Real.rpow t0 p : ℝ) : EReal) * (r0 : EReal) ≤ ((t0 * r0 : ℝ) : EReal) := by
        exact_mod_cast hmul_le_real
      have ht0_le1' : t0 * r0 ≤ 1 := by
        have : r0 / (r0 + 1) ≤ 1 := by
          have hpos : 0 < r0 + 1 := by linarith
          have hle : r0 ≤ r0 + 1 := by linarith
          simpa [div_eq_mul_inv, mul_comm] using
            (div_le_one hpos).2 hle
        have htr : t0 * r0 = r0 / (r0 + 1) := by
          simp [t0, div_eq_mul_inv, mul_comm]
        simpa [htr] using this
      have hle1 :
          ((t0 * r0 : ℝ) : EReal) ≤ (1 : EReal) := by exact_mod_cast ht0_le1'
      have hle1' :
          ((Real.rpow t0 p : ℝ) : EReal) * (r0 : EReal) ≤ (1 : EReal) := hmul_le.trans hle1
      simpa [hhom, hr0] using hle1'
    let seq : ℕ → Fin n → ℝ := fun m => ((1 / (m + 1 : ℕ) : ℝ)) • y0
    have hseq_tendsto : Tendsto seq Filter.atTop (𝓝 (0 : Fin n → ℝ)) := by
      have hscalar :
          Tendsto (fun m : ℕ => (1 / (m + 1 : ℕ) : ℝ)) Filter.atTop (𝓝 (0 : ℝ)) := by
        simpa [Nat.cast_add, Nat.cast_one, add_comm, add_left_comm, add_assoc] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa [seq] using
        (Filter.Tendsto.smul_const (f := fun m : ℕ => (1 / (m + 1 : ℕ) : ℝ)) (a := y0)
          hscalar)
    have hseq_mem : ∀ m, f (seq m) ≤ (1 : EReal) := by
      intro m
      have htpos : 0 < (1 / (m + 1 : ℕ) : ℝ) := by
        exact one_div_pos.mpr (by exact_mod_cast (Nat.succ_pos m))
      have hhom :
          f (seq m) =
            ((Real.rpow (1 / (m + 1 : ℕ) : ℝ) p : ℝ) : EReal) * f y0 := by
        simpa [seq] using hf_hom y0 (1 / (m + 1 : ℕ) : ℝ) htpos
      have hpow_le_one :
          ((Real.rpow (1 / (m + 1 : ℕ) : ℝ) p : ℝ) : EReal) ≤ (1 : EReal) := by
        have ht0 : 0 ≤ (1 / (m + 1 : ℕ) : ℝ) := by
          exact le_of_lt (one_div_pos.mpr (by exact_mod_cast (Nat.succ_pos m)))
        have ht1 : (1 / (m + 1 : ℕ) : ℝ) ≤ 1 := by
          simpa [one_div] using (Nat.cast_inv_le_one (m + 1))
        have hp' : 0 ≤ p := by linarith
        exact_mod_cast (Real.rpow_le_one ht0 ht1 hp')
      by_cases hy0_nonpos : f y0 ≤ (0 : EReal)
      ·
        have hmul_le :
            ((Real.rpow (1 / (m + 1 : ℕ) : ℝ) p : ℝ) : EReal) * f y0 ≤
              ((Real.rpow (1 / (m + 1 : ℕ) : ℝ) p : ℝ) : EReal) * (0 : EReal) := by
          refine mul_le_mul_of_nonneg_left hy0_nonpos ?_
          exact_mod_cast (le_of_lt (Real.rpow_pos_of_pos htpos p))
        have hmul_zero :
            ((Real.rpow (1 / (m + 1 : ℕ) : ℝ) p : ℝ) : EReal) * (0 : EReal) = (0 : EReal) := by
          simp
        have hle0 :
            ((Real.rpow (1 / (m + 1 : ℕ) : ℝ) p : ℝ) : EReal) * f y0 ≤ (0 : EReal) := by
          simpa [hmul_zero] using hmul_le
        have hle1 :
            ((Real.rpow (1 / (m + 1 : ℕ) : ℝ) p : ℝ) : EReal) * f y0 ≤ (1 : EReal) :=
          hle0.trans (by simp)
        simpa [hhom] using hle1
      ·
        have hy0_pos : (0 : EReal) < f y0 := lt_of_not_ge hy0_nonpos
        have hmul_le :
            ((Real.rpow (1 / (m + 1 : ℕ) : ℝ) p : ℝ) : EReal) * f y0 ≤
              (1 : EReal) * f y0 := by
          exact mul_le_mul_of_nonneg_right hpow_le_one (le_of_lt hy0_pos)
        have hmul_le' :
            ((Real.rpow (1 / (m + 1 : ℕ) : ℝ) p : ℝ) : EReal) * f y0 ≤ f y0 := by
          simpa using (by simpa using hmul_le)
        have hle1 :
            ((Real.rpow (1 / (m + 1 : ℕ) : ℝ) p : ℝ) : EReal) * f y0 ≤ (1 : EReal) :=
          hmul_le'.trans hy0_le1
        simpa [hhom] using hle1
    have hmem_closure :
        (0 : Fin n → ℝ) ∈ closure {x | f x ≤ (1 : EReal)} := by
      refine mem_closure_of_tendsto hseq_tendsto ?_
      exact Eventually.of_forall hseq_mem
    have hmem :
        (0 : Fin n → ℝ) ∈ {x | f x ≤ (1 : EReal)} := by
      simpa [hsub_closed.closure_eq] using hmem_closure
    have h0le1 : f 0 ≤ (1 : EReal) := by simpa using hmem
    intro htop
    have : (⊤ : EReal) ≤ (1 : EReal) := by simpa [htop] using h0le1
    exact (not_top_le_coe 1) this

/-- A closed proper convex function that is positively homogeneous of degree `p > 1`
is gauge-like. -/
lemma isGaugeLike_of_closedProperConvex_posHomogeneous {n : ℕ} {p : ℝ}
    {f : (Fin n → ℝ) → EReal} (hp : 1 < p)
    (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hf_hom : PositivelyHomogeneousOfDegree (n := n) p f) :
    IsGaugeLike f := by
  classical
  have hconv : ConvexFunctionOn (S := (Set.univ : Set (Fin n → ℝ))) f := hf_proper.1
  have h0_ne_top : f 0 ≠ ⊤ :=
    f0_ne_top_of_closedProperConvex_posHomogeneous hp hf_closed hf_proper hf_hom
  have h0_ne_bot : f 0 ≠ ⊥ := by
    rcases hf_proper with ⟨_hconv, _hne_epi, hne_bot⟩
    exact hne_bot 0 (by simp)
  set r0 : ℝ := (f 0).toReal
  have hr0 : (r0 : EReal) = f 0 := by
    simpa [r0] using (EReal.coe_toReal (x := f 0) h0_ne_top h0_ne_bot)
  have hhom0 :
      f 0 = ((Real.rpow 2 p : ℝ) : EReal) * f 0 := by
    simpa using hf_hom (0 : Fin n → ℝ) 2 (by norm_num)
  have hhom0' : (r0 : EReal) = ((Real.rpow 2 p * r0 : ℝ) : EReal) := by
    simpa [hr0, EReal.coe_mul] using hhom0
  have hhom0_real : r0 = Real.rpow 2 p * r0 := by
    exact (EReal.coe_eq_coe_iff).1 hhom0'
  have hpow_gt : 1 < Real.rpow 2 p := by
    have h2 : (1 : ℝ) < 2 := by norm_num
    have hp0 : 0 < p := by linarith
    exact Real.one_lt_rpow h2 hp0
  have hr0_eq : r0 = 0 := by
    have hmul : (Real.rpow 2 p - 1) * r0 = 0 := by
      nlinarith [hhom0_real]
    have hpow_ne : Real.rpow 2 p - 1 ≠ 0 := by linarith [hpow_gt]
    have hzero := mul_eq_zero.mp hmul
    rcases hzero with hzero | hzero
    · exact (hpow_ne hzero).elim
    · exact hzero
  have h0_eq : f 0 = 0 := by
    have : (r0 : EReal) = (0 : EReal) := by simp [hr0_eq]
    simpa [hr0] using this
  have hnotbot : ∀ x ∈ (Set.univ : Set (Fin n → ℝ)), f x ≠ ⊥ := by
    intro x hx
    exact hf_proper.2.2 x (by simp)
  have hineq :=
    (convexFunctionOn_iff_segment_inequality (C := (Set.univ : Set (Fin n → ℝ))) (f := f)
          (hC := by simpa using (convex_univ : Convex ℝ (Set.univ : Set (Fin n → ℝ))))
          (hnotbot := hnotbot)).1 hconv
  have hnonneg : ∀ x : Fin n → ℝ, (0 : EReal) ≤ f x := by
    intro x
    by_cases hx_top : f x = ⊤
    · simp [hx_top]
    · have hx_bot : f x ≠ ⊥ := hf_proper.2.2 x (by simp)
      set t : ℝ := (1 / 2 : ℝ)
      have ht0 : 0 < t := by norm_num
      have ht1 : t < 1 := by norm_num
      have hconv_t :
          f (t • x) ≤ ((1 - t : ℝ) : EReal) * f 0 + ((t : ℝ) : EReal) * f x := by
        simpa [t, add_comm, add_left_comm, add_assoc] using
          hineq 0 (by simp) x (by simp) t ht0 ht1
      have hconv_t' :
          f (t • x) ≤ ((t : ℝ) : EReal) * f x := by
        simpa [h0_eq, t, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hconv_t
      have hhom_t :
          f (t • x) = ((Real.rpow t p : ℝ) : EReal) * f x := by
        simpa [t] using hf_hom x t ht0
      have hineq_t :
          ((Real.rpow t p : ℝ) : EReal) * f x ≤ ((t : ℝ) : EReal) * f x := by
        simpa [hhom_t] using hconv_t'
      set rx : ℝ := (f x).toReal
      have hrx : (rx : EReal) = f x := by
        simpa [rx] using (EReal.coe_toReal (x := f x) hx_top hx_bot)
      have hineq_real : Real.rpow t p * rx ≤ t * rx := by
        have hineq' : (rx : EReal) = f x := hrx
        have hineq'' :
            ((Real.rpow t p * rx : ℝ) : EReal) ≤ ((t * rx : ℝ) : EReal) := by
          simpa [hineq', EReal.coe_mul] using hineq_t
        exact (EReal.coe_le_coe_iff).1 hineq''
      have hpow_lt : Real.rpow t p < t := by
        exact Real.rpow_lt_self_of_lt_one ht0 ht1 hp
      have hmul_nonneg : 0 ≤ (t - Real.rpow t p) * rx := by
        nlinarith [hineq_real]
      have hpos : 0 < t - Real.rpow t p := by linarith [hpow_lt]
      have hrx_nonneg : 0 ≤ rx := by
        have hcases := (mul_nonneg_iff).1 hmul_nonneg
        rcases hcases with ⟨_, hrx_nonneg⟩ | ⟨hneg, _hrx_nonpos⟩
        · exact hrx_nonneg
        · exact (False.elim (not_lt_of_ge hneg hpos))
      have : (0 : EReal) ≤ (rx : EReal) := by exact_mod_cast hrx_nonneg
      simpa [hrx] using this
  have hmin : f 0 = sInf (Set.range f) := by
    apply le_antisymm
    · refine le_sInf ?_
      intro y hy
      rcases hy with ⟨x, rfl⟩
      simpa [h0_eq] using hnonneg x
    · exact sInf_le ⟨0, rfl⟩
  refine ⟨hconv, hmin, ?_⟩
  intro α β hα0 hαtop hβ0 hβtop
  set αr : ℝ := α.toReal
  set βr : ℝ := β.toReal
  have hαtop' : α ≠ ⊤ := ne_of_lt hαtop
  have hβtop' : β ≠ ⊤ := ne_of_lt hβtop
  have h0ltα : (0 : EReal) < α := by simpa [h0_eq] using hα0
  have h0ltβ : (0 : EReal) < β := by simpa [h0_eq] using hβ0
  have hαbot' : α ≠ ⊥ := by
    intro hbot
    have h0ltα' := h0ltα
    simp [hbot] at h0ltα'
  have hβbot' : β ≠ ⊥ := by
    intro hbot
    have h0ltβ' := h0ltβ
    simp [hbot] at h0ltβ'
  have hαcoe : (αr : EReal) = α := by
    simpa [αr] using (EReal.coe_toReal (x := α) hαtop' hαbot')
  have hβcoe : (βr : EReal) = β := by
    simpa [βr] using (EReal.coe_toReal (x := β) hβtop' hβbot')
  have hαrpos : 0 < αr := by
    have : (0 : EReal) < (αr : EReal) := by simpa [hαcoe] using h0ltα
    exact (EReal.coe_lt_coe_iff).1 this
  have hβrpos : 0 < βr := by
    have : (0 : EReal) < (βr : EReal) := by simpa [hβcoe] using h0ltβ
    exact (EReal.coe_lt_coe_iff).1 this
  set t : ℝ := Real.rpow (αr / βr) (1 / p)
  have htpos : 0 < t := Real.rpow_pos_of_pos (div_pos hαrpos hβrpos) (1 / p)
  have hsub :
      {x | f x ≤ (αr : EReal)} = t • {x | f x ≤ (βr : EReal)} := by
    simpa [t] using
      (sublevel_eq_smul_sublevel_of_posHomogeneous (f := f) (p := p) (hp := by linarith)
        hf_hom hαrpos hβrpos)
  refine ⟨t, htpos, ?_⟩
  simpa [hαcoe, hβcoe] using hsub
/-- A closed proper convex function that is positively homogeneous of degree `p > 1`
vanishes at the origin. -/
theorem zero_value_of_closedProperConvex_posHomogeneous {n : ℕ} {p : ℝ}
    {f : (Fin n → ℝ) → EReal} (hp : 1 < p)
    (hf_closed : ERealFunction.ClosedConvexFunction f)
    (hf_proper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (hf_hom : PositivelyHomogeneousOfDegree (n := n) p f) :
    f 0 = 0 := by
  have h0_ne_top : f 0 ≠ ⊤ :=
    f0_ne_top_of_closedProperConvex_posHomogeneous hp hf_closed hf_proper hf_hom
  have h0_ne_bot : f 0 ≠ ⊥ := by
    exact hf_proper.2.2 0 (by simp)
  set r0 : ℝ := (f 0).toReal
  have hr0 : (r0 : EReal) = f 0 := by
    simpa [r0] using (EReal.coe_toReal (x := f 0) h0_ne_top h0_ne_bot)
  have hhom0 : f 0 = ((Real.rpow 2 p : ℝ) : EReal) * f 0 := by
    simpa using hf_hom (0 : Fin n → ℝ) 2 (by norm_num)
  have hhom0' : r0 = Real.rpow 2 p * r0 := by
    have : (r0 : EReal) = ((Real.rpow 2 p * r0 : ℝ) : EReal) := by
      simpa [hr0, EReal.coe_mul] using hhom0
    exact (EReal.coe_eq_coe_iff).1 this
  have hpow_gt : 1 < Real.rpow 2 p := by
    have h2 : (1 : ℝ) < 2 := by norm_num
    have hp0 : 0 < p := by linarith
    exact Real.one_lt_rpow h2 hp0
  have hr0_eq : r0 = 0 := by
    have hmul : (Real.rpow 2 p - 1) * r0 = 0 := by
      nlinarith [hhom0']
    have hpow_ne : Real.rpow 2 p - 1 ≠ 0 := by
      linarith [hpow_gt]
    have hzero := mul_eq_zero.mp hmul
    rcases hzero with hzero | hzero
    · exact (hpow_ne hzero).elim
    · exact hzero
  have : (r0 : EReal) = (0 : EReal) := by
    simp [hr0_eq]
  simpa [hr0] using this

/-- Gauge-like functions with `f 0 = 0` are nonnegative. -/
theorem IsGaugeLike.nonneg_of_zero {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf : IsGaugeLike f) (h0 : f 0 = 0) : ∀ x : Fin n → ℝ, (0 : EReal) ≤ f x := by
  intro x
  rcases hf with ⟨_hconv, hmin, _hhom⟩
  have hx : f x ∈ Set.range f := ⟨x, rfl⟩
  have hle : sInf (Set.range f) ≤ f x := sInf_le hx
  simpa [hmin.symm, h0] using hle

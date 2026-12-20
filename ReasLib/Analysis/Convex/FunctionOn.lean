/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xuran Sun, Zaiwen Wen, Yifan Bai, Shu Miao, Zhiyan Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Semicontinuity.EReal
public import ReasLib.Analysis.Convex.Function
public import Mathlib.Algebra.BigOperators.Field
public import ReasLib.Data.EReal.Function
public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Data.EReal.FiniteSum
public import ReasLib.Data.EReal.RealBounds

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Extended-real convex functions on coordinate spaces

A function is convex on a set when its epigraph with real heights is convex.
Its effective domain is the projection of that epigraph and is therefore convex
whenever the function is convex. For functions that avoid negative infinity,
the module characterizes convexity by segment inequalities on convex sets and
by finite Jensen inequalities on the whole coordinate space.

The epigraph of a pointwise supremum is the intersection of the component
epigraphs. The module also relates the extended-real definition to real-valued
convexity on sets where the function is finite and defines affine functions
through finiteness, convexity, and concavity.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Sections 4, 5, 8, and 12.
-/

@[expose] public section

open scoped Matrix Topology

/-- Let `f` be a function with values in `R` union
`{plus or minus infinity}` whose domain is a subset `S` of `R^n`. The set
`{(x, mu) | x in S, mu in R, mu >= f x}` is called the epigraph of `f`,
denoted `epi f`. -/
def epigraph {n : Nat} (S : Set (Fin n -> Real)) (f : (Fin n -> Real) -> EReal) :
    Set (Prod (Fin n -> Real) Real) :=
  {p | And (S p.1) (f p.1 <= (p.2 : EReal))}

/-- A function `f` on `S` is a convex function if `epi f` is
convex as a subset of `R^{n+1}`. -/
def ConvexFunctionOn {n : Nat} (S : Set (Fin n -> Real)) (f : (Fin n -> Real) -> EReal) :
    Prop :=
  Convex ℝ (epigraph S f)

/-- Convexity of an extended-real-valued function on the whole coordinate space.
Its effective domain consists of the points where its value is below `⊤`. -/
def ConvexFunction {n : Nat} (f : (Fin n -> Real) -> EReal) : Prop :=
  ConvexFunctionOn (Set.univ) f

/-- If `x ∈ S` and `f x ≤ μ`, then `(x, μ)` belongs to the epigraph. -/
lemma epigraph_mem_of_le_aux {n : Nat} {S : Set (Fin n → Real)}
    {f : (Fin n → Real) → EReal} {x : Fin n → Real} {μ : Real}
    (hx : x ∈ S) (hμ : f x ≤ (μ : EReal)) : (x, μ) ∈ epigraph S f := by
  exact And.intro hx hμ

/-- Convexity of the epigraph yields convex combinations of its points. -/
lemma convex_combo_mem_epigraph_aux {n : Nat} {S : Set (Fin n → Real)}
    {f : (Fin n → Real) → EReal} {x y : Fin n → Real} {μ v t : Real}
    (hconv : Convex ℝ (epigraph S f))
    (hx : (x, μ) ∈ epigraph S f) (hy : (y, v) ∈ epigraph S f)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) • (x, μ) + t • (y, v) ∈ epigraph S f := by
  have ht1' : 0 ≤ (1 - t) := by linarith
  have hsum : (1 - t) + t = (1 : Real) := by ring
  simpa using hconv hx hy ht1' ht0 hsum

/-- Unpack epigraph membership of a convex combination. -/
lemma epigraph_combo_proj_aux {n : Nat} {S : Set (Fin n → Real)}
    {f : (Fin n → Real) → EReal} {x y : Fin n → Real} {μ v t : Real} :
    ((1 - t) • (x, μ) + t • (y, v)) ∈ epigraph S f →
      ((1 - t) • x + t • y) ∈ S ∧
        f ((1 - t) • x + t • y) ≤
          (((1 - t) * μ + t * v : Real) : EReal) := by
  intro hmem
  have hmem' :
      S ((1 - t) • (x, μ) + t • (y, v)).1 ∧
        f ((1 - t) • (x, μ) + t • (y, v)).1 ≤
          (((1 - t) • (x, μ) + t • (y, v)).2 : EReal) := by
    simpa [epigraph] using hmem
  rcases hmem' with ⟨hS, hle⟩
  refine ⟨?_, ?_⟩
  · simpa using! hS
  · simpa [smul_eq_mul] using hle

/-- For a convex extended-real-valued function on `S`, a convex combination of
two points in its real-height epigraph has base point in `S` and bounds the function there
by the corresponding combination of the two heights. -/
lemma convexFunctionOn_epigraph_condition {n : Nat} {S : Set (Fin n -> Real)}
    {f : (Fin n -> Real) -> EReal} (hf : ConvexFunctionOn S f) :
    ∀ x ∈ S, ∀ y ∈ S, ∀ μ v : Real,
      f x ≤ (μ : EReal) → f y ≤ (v : EReal) →
      ∀ t : Real, 0 ≤ t → t ≤ 1 →
        ((1 - t) • x + t • y) ∈ S ∧
          f ((1 - t) • x + t • y) ≤
            (((1 - t) * μ + t * v : Real) : EReal) := by
  intro x hx y hy μ v hμ hv t ht0 ht1
  have hconv : Convex ℝ (epigraph S f) := by
    simpa [ConvexFunctionOn] using hf
  have hx_epi : (x, μ) ∈ epigraph S f := epigraph_mem_of_le_aux (x := x) (μ := μ) hx hμ
  have hy_epi : (y, v) ∈ epigraph S f := epigraph_mem_of_le_aux (x := y) (μ := v) hy hv
  have hmem :
      (1 - t) • (x, μ) + t • (y, v) ∈ epigraph S f :=
    convex_combo_mem_epigraph_aux (x := x) (y := y) (μ := μ) (v := v) (t := t)
      hconv hx_epi hy_epi ht0 ht1
  exact epigraph_combo_proj_aux (x := x) (y := y) (μ := μ) (v := v) (t := t) hmem

/-- Convexity of the epigraph gives a real upper bound along segments. -/
lemma epigraph_combo_ineq_aux {n : Nat} {S : Set (Fin n → Real)}
    {f : (Fin n → Real) → EReal} {x y : Fin n → Real} {μ v t : Real}
    (hconv : Convex ℝ (epigraph S f))
    (hx : x ∈ S) (hy : y ∈ S)
    (hμ : f x ≤ (μ : EReal)) (hv : f y ≤ (v : EReal))
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    f ((1 - t) • x + t • y) ≤ (((1 - t) * μ + t * v : Real) : EReal) := by
  have hx_epi : (x, μ) ∈ epigraph S f := epigraph_mem_of_le_aux (x := x) (μ := μ) hx hμ
  have hy_epi : (y, v) ∈ epigraph S f := epigraph_mem_of_le_aux (x := y) (μ := v) hy hv
  have hmem :
      (1 - t) • (x, μ) + t • (y, v) ∈ epigraph S f :=
    convex_combo_mem_epigraph_aux (x := x) (y := y) (μ := μ) (v := v) (t := t)
      hconv hx_epi hy_epi ht0 ht1
  exact (epigraph_combo_proj_aux (x := x) (y := y) (μ := μ) (v := v) (t := t) hmem).2

/-- Let `f` be a function from `C` to `(-∞, +∞]`, where `C` is convex.
Then `f` is convex on `C` iff
`f ((1 - λ) • x + λ • y) ≤ (1 - λ) * f x + λ * f y` for `0 < λ < 1`,
for every `x` and `y` in `C`. -/
theorem convexFunctionOn_iff_segment_inequality {n : Nat} {C : Set (Fin n -> Real)}
    {f : (Fin n -> Real) → EReal} (hC : Convex ℝ C)
    (hnotbot : ∀ x ∈ C, f x ≠ ⊥) :
    ConvexFunctionOn C f ↔
      ∀ x ∈ C, ∀ y ∈ C, ∀ t : Real, 0 < t → t < 1 →
        f ((1 - t) • x + t • y) ≤
          ((1 - t : Real) : EReal) * f x + ((t : Real) : EReal) * f y := by
  constructor
  · intro hf x hx y hy t ht0 ht1
    have hconv : Convex ℝ (epigraph C f) := by
      simpa [ConvexFunctionOn] using hf
    have ht0' : 0 ≤ t := le_of_lt ht0
    have ht1' : t ≤ 1 := le_of_lt ht1
    have ht0E : (0 : EReal) < (t : EReal) := (EReal.coe_pos).2 ht0
    have ht1E : (0 : EReal) < ((1 - t) : EReal) :=
      (EReal.coe_pos).2 (sub_pos.mpr ht1)
    by_cases hx_top : f x = ⊤
    · have hne : ((t : Real) : EReal) * f y ≠ ⊥ := by
        by_cases hy_top : f y = ⊤
        · have htop : ((t : Real) : EReal) * f y = ⊤ := by
            simpa [hy_top] using (EReal.mul_top_of_pos ht0E)
          simp [htop]
        · have hy_bot : f y ≠ ⊥ := hnotbot y hy
          have hfy :
              ((t : Real) : EReal) * f y = ((t * (f y).toReal : Real) : EReal) := by
            have hfy' : ((f y).toReal : EReal) = f y :=
              EReal.coe_toReal hy_top hy_bot
            calc
              ((t : Real) : EReal) * f y =
                  ((t : Real) : EReal) * ((f y).toReal : EReal) := by
                    simp [hfy']
              _ = ((t * (f y).toReal : Real) : EReal) := by
                    simp [EReal.coe_mul]
          simpa [hfy] using (EReal.coe_ne_bot (t * (f y).toReal))
      have htop :
          ((1 - t : Real) : EReal) * f x + ((t : Real) : EReal) * f y = ⊤ := by
        have hfx : ((1 - t : Real) : EReal) * f x = ⊤ := by
          simpa [hx_top] using (EReal.mul_top_of_pos ht1E)
        calc
          ((1 - t : Real) : EReal) * f x + ((t : Real) : EReal) * f y =
              ⊤ + ((t : Real) : EReal) * f y := by
                rw [hfx]
          _ = ⊤ := EReal.top_add_of_ne_bot hne
      calc
        f ((1 - t) • x + t • y) ≤ ⊤ := le_top
        _ = ((1 - t : Real) : EReal) * f x + ((t : Real) : EReal) * f y := by
              symm; exact htop
    · by_cases hy_top : f y = ⊤
      · have hne : ((1 - t : Real) : EReal) * f x ≠ ⊥ := by
          have hx_bot : f x ≠ ⊥ := hnotbot x hx
          have hfx :
              ((1 - t : Real) : EReal) * f x =
                (((1 - t) * (f x).toReal : Real) : EReal) := by
            have hfx' : ((f x).toReal : EReal) = f x :=
              EReal.coe_toReal hx_top hx_bot
            calc
              ((1 - t : Real) : EReal) * f x =
                  ((1 - t : Real) : EReal) * ((f x).toReal : EReal) := by
                    simp [hfx']
              _ = (((1 - t) * (f x).toReal : Real) : EReal) := by
                    simp [EReal.coe_mul]
          have hne' :
              (((1 - t) * (f x).toReal : Real) : EReal) ≠ ⊥ :=
            EReal.coe_ne_bot ((1 - t) * (f x).toReal)
          intro hbot
          apply hne'
          have hbot' := hbot
          rw [hfx] at hbot'
          exact hbot'
        have htop :
            ((1 - t : Real) : EReal) * f x + ((t : Real) : EReal) * f y = ⊤ := by
          have hfy : ((t : Real) : EReal) * f y = ⊤ := by
            simpa [hy_top] using (EReal.mul_top_of_pos ht0E)
          calc
            ((1 - t : Real) : EReal) * f x + ((t : Real) : EReal) * f y =
                ((1 - t : Real) : EReal) * f x + ⊤ := by simp [hfy]
            _ = ⊤ := EReal.add_top_of_ne_bot hne
        calc
          f ((1 - t) • x + t • y) ≤ ⊤ := le_top
          _ = ((1 - t : Real) : EReal) * f x + ((t : Real) : EReal) * f y := by
                symm; exact htop
      · have hx_bot : f x ≠ ⊥ := hnotbot x hx
        have hy_bot : f y ≠ ⊥ := hnotbot y hy
        have hμ : f x ≤ (f x).toReal := EReal.le_coe_toReal hx_top
        have hv : f y ≤ (f y).toReal := EReal.le_coe_toReal hy_top
        have hle :=
          epigraph_combo_ineq_aux (S := C) (f := f) (x := x) (y := y)
            (μ := (f x).toReal) (v := (f y).toReal) hconv hx hy hμ hv ht0' ht1'
        have hfx : ((f x).toReal : EReal) = f x :=
          EReal.coe_toReal hx_top hx_bot
        have hfy : ((f y).toReal : EReal) = f y :=
          EReal.coe_toReal hy_top hy_bot
        have hcoeff :
            (((1 - t) * (f x).toReal + t * (f y).toReal : Real) : EReal) =
              ((1 - t : Real) : EReal) * f x + ((t : Real) : EReal) * f y := by
          calc
            (((1 - t) * (f x).toReal + t * (f y).toReal : Real) : EReal) =
                (((1 - t) * (f x).toReal : Real) : EReal) +
                  ((t * (f y).toReal : Real) : EReal) := by
                    simp [EReal.coe_add]
            _ = ((1 - t : Real) : EReal) * ((f x).toReal : EReal) +
                ((t : Real) : EReal) * ((f y).toReal : EReal) := by
                  simp [EReal.coe_mul]
            _ = ((1 - t : Real) : EReal) * f x + ((t : Real) : EReal) * f y := by
                  simp [hfx, hfy]
        simpa [hcoeff] using hle
  · intro hseg p hp q hq a b ha hb hab
    rcases p with ⟨x, μ⟩
    rcases q with ⟨y, v⟩
    have hx : x ∈ C := hp.1
    have hy : y ∈ C := hq.1
    have hμ : f x ≤ (μ : EReal) := hp.2
    have hv : f y ≤ (v : EReal) := hq.2
    have hmemC : (a • x + b • y) ∈ C := hC hx hy ha hb hab
    have hle :
        f (a • x + b • y) ≤ ((a * μ + b * v : Real) : EReal) := by
      by_cases h0 : b = 0
      · subst h0
        have ha' : a = 1 := by linarith [hab]
        subst ha'
        simpa using hμ
      by_cases h1 : b = 1
      · subst h1
        have ha' : a = 0 := by linarith [hab]
        subst ha'
        simpa using hv
      have hb0 : 0 < b := lt_of_le_of_ne hb (Ne.symm h0)
      have hb1 : b < 1 := lt_of_le_of_ne (by linarith : b ≤ 1) h1
      have ha' : a = 1 - b := by linarith
      have hseg' := hseg x hx y hy b hb0 hb1
      have hseg'' :
          f (a • x + b • y) ≤
            ((1 - b : Real) : EReal) * f x + ((b : Real) : EReal) * f y := by
        simpa [ha', smul_eq_mul] using hseg'
      have hnonneg1 : (0 : EReal) ≤ ((1 - b : Real) : EReal) :=
        (EReal.coe_nonneg).2 (by linarith [ha, hb, hab])
      have hnonneg2 : (0 : EReal) ≤ ((b : Real) : EReal) :=
        (EReal.coe_nonneg).2 hb
      have hmul1 :
          ((1 - b : Real) : EReal) * f x ≤ ((1 - b : Real) : EReal) * μ := by
        exact mul_le_mul_of_nonneg_left hμ hnonneg1
      have hmul2 :
          ((b : Real) : EReal) * f y ≤ ((b : Real) : EReal) * v := by
        exact mul_le_mul_of_nonneg_left hv hnonneg2
      have hmul := add_le_add hmul1 hmul2
      have hle' :
          f (a • x + b • y) ≤ ((1 - b : Real) : EReal) * μ + ((b : Real) : EReal) * v :=
        hseg''.trans hmul
      have hcoeff :
          ((1 - b : Real) : EReal) * μ + ((b : Real) : EReal) * v =
            ((a * μ + b * v : Real) : EReal) := by
        calc
          ((1 - b : Real) : EReal) * μ + ((b : Real) : EReal) * v =
              ((a : Real) : EReal) * μ + ((b : Real) : EReal) * v := by
                simp [ha']
          _ = ((a * μ + b * v : Real) : EReal) := by
                calc
                  ((a : Real) : EReal) * μ + ((b : Real) : EReal) * v =
                      ((a * μ : Real) : EReal) + ((b * v : Real) : EReal) := by
                        simp [EReal.coe_mul]
                  _ = ((a * μ + b * v : Real) : EReal) := by
                        simp [EReal.coe_add]
      calc
        f (a • x + b • y) ≤ ((1 - b : Real) : EReal) * μ + ((b : Real) : EReal) * v := hle'
        _ = ((a * μ + b * v : Real) : EReal) := hcoeff
    exact ⟨hmemC, hle⟩

/-- Strict segment bounds yield a non-strict bound with real upper bounds. -/
private lemma segment_inequality_le_of_strict {n : Nat} {f : (Fin n → Real) → EReal}
    (hstrict : ∀ x y : (Fin n → Real), ∀ α β : Real, ∀ t : Real,
        f x < (α : EReal) → f y < (β : EReal) → 0 < t → t < 1 →
          f ((1 - t) • x + t • y) <
            ((1 - t : Real) : EReal) * (α : EReal) + ((t : Real) : EReal) * (β : EReal)) :
    ∀ x y : (Fin n → Real), ∀ μ v t : Real,
      f x ≤ (μ : EReal) → f y ≤ (v : EReal) → 0 < t → t < 1 →
        f ((1 - t) • x + t • y) ≤
          (((1 - t) * μ + t * v : Real) : EReal) := by
  intro x y μ v t hμ hv ht0 ht1
  refine (EReal.le_of_forall_lt_iff_le).1 ?_
  intro z hz
  let w : Real := (1 - t) * μ + t * v
  have hz' : w < z := by
    have hz'' : ((w : Real) : EReal) < (z : EReal) := by
      simpa [w] using hz
    exact (EReal.coe_lt_coe_iff).1 hz''
  let ε : Real := z - w
  have hε : 0 < ε := sub_pos.mpr hz'
  have hμlt : f x < ((μ + ε : Real) : EReal) := by
    have hμlt' : (μ : EReal) < ((μ + ε : Real) : EReal) := by
      have : μ < μ + ε := by linarith [hε]
      exact (EReal.coe_lt_coe_iff).2 this
    exact lt_of_le_of_lt hμ hμlt'
  have hvlt : f y < ((v + ε : Real) : EReal) := by
    have hvlt' : (v : EReal) < ((v + ε : Real) : EReal) := by
      have : v < v + ε := by linarith [hε]
      exact (EReal.coe_lt_coe_iff).2 this
    exact lt_of_le_of_lt hv hvlt'
  have hstrict' :=
    hstrict x y (μ + ε) (v + ε) t hμlt hvlt ht0 ht1
  have hcoeff : (1 - t) * (μ + ε) + t * (v + ε) = z := by
    dsimp [ε, w]
    ring
  have hstrict'' :
      f ((1 - t) • x + t • y) < (z : EReal) := by
    have hstrict''' :
        f ((1 - t) • x + t • y) <
          (((1 - t) * (μ + ε) + t * (v + ε) : Real) : EReal) := by
      simpa [EReal.coe_add, EReal.coe_mul] using hstrict'
    simpa [hcoeff] using hstrict'''
  exact le_of_lt hstrict''

/-- Let `f` be a function from `ℝ^n` to `[-∞, +∞]`. Then `f` is convex
iff `f ((1 - λ) • x + λ • y) < (1 - λ) * α + λ * β` for `0 < λ < 1`,
whenever `f x < α` and `f y < β`. -/
theorem convexFunctionOn_univ_iff_strict_inequality {n : Nat}
    {f : (Fin n -> Real) → EReal} :
    ConvexFunctionOn (Set.univ) f ↔
      ∀ x y : (Fin n → Real), ∀ α β : Real, ∀ t : Real,
        f x < (α : EReal) → f y < (β : EReal) →
        0 < t → t < 1 →
          f ((1 - t) • x + t • y) <
            ((1 - t : Real) : EReal) * (α : EReal) + ((t : Real) : EReal) * (β : EReal) := by
  constructor
  · intro hconv x y α β t hfx hfy ht0 ht1
    rcases ereal_exists_real_between_of_lt hfx with ⟨μ, hμ, hμ_lt⟩
    rcases ereal_exists_real_between_of_lt hfy with ⟨v, hv, hv_lt⟩
    have hconv' : Convex ℝ (epigraph Set.univ f) := by
      simpa [ConvexFunctionOn] using hconv
    have ht0' : 0 ≤ t := le_of_lt ht0
    have ht1' : t ≤ 1 := le_of_lt ht1
    have hle :=
      epigraph_combo_ineq_aux (S := Set.univ) (f := f) (x := x) (y := y)
        (μ := μ) (v := v) hconv' (by simp) (by simp) hμ hv ht0' ht1'
    have hle' :
        f ((1 - t) • x + t • y) ≤
          ((1 - t : Real) : EReal) * (μ : EReal) + ((t : Real) : EReal) * (v : EReal) := by
      simpa [EReal.coe_mul, EReal.coe_add] using hle
    have hlt :=
      ereal_convex_combo_lt_of_lt (μ := μ) (α := α) (v := v) (β := β) hμ_lt hv_lt ht0 ht1
    exact lt_of_le_of_lt hle' hlt
  · intro hstrict
    unfold ConvexFunctionOn
    intro p hp q hq a b ha hb hab
    rcases p with ⟨x, μ⟩
    rcases q with ⟨y, v⟩
    have hμ : f x ≤ (μ : EReal) := hp.2
    have hv : f y ≤ (v : EReal) := hq.2
    have hle :
        f (a • x + b • y) ≤ ((a * μ + b * v : Real) : EReal) := by
      by_cases h0 : b = 0
      · subst h0
        have ha' : a = 1 := by linarith [hab]
        subst ha'
        simpa using hμ
      by_cases h1 : b = 1
      · subst h1
        have ha' : a = 0 := by linarith [hab]
        subst ha'
        simpa using hv
      have hb0 : 0 < b := lt_of_le_of_ne hb (Ne.symm h0)
      have hb1 : b < 1 := lt_of_le_of_ne (by linarith : b ≤ 1) h1
      have ha' : a = 1 - b := by linarith
      have hseg :=
        segment_inequality_le_of_strict (f := f) hstrict x y μ v b hμ hv hb0 hb1
      simpa [ha', smul_eq_mul] using hseg
    have hmem : (a • x + b • y) ∈ (Set.univ : Set (Fin n → Real)) := by
      simp
    exact ⟨hmem, hle⟩

/-- If nonnegative weights sum to one and the head weight is one, all tail weights vanish. -/
private lemma tail_weights_zero_of_head_eq_one {m : Nat} {w : Fin (m + 1) → Real}
    (hw : ∀ i, 0 ≤ w i) (hsum : (∑ i : Fin (m + 1), w i) = 1) (h0 : w 0 = 1) :
    ∀ i : Fin m, w (Fin.succ i) = 0 := by
  classical
  have hsum' : (∑ i : Fin m, w (Fin.succ i)) = 0 := by
    have hsum'' : w 0 + ∑ i : Fin m, w (Fin.succ i) = 1 := by
      simpa [Fin.sum_univ_succ] using hsum
    linarith [h0, hsum'']
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ w (Fin.succ i) := by
    intro i hi
    exact hw _
  have hzero :
      ∀ i ∈ (Finset.univ : Finset (Fin m)), w (Fin.succ i) = 0 := by
    exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 (by simpa using hsum')
  intro i
  simpa using hzero i (by simp)

/-- Jensen inequality from convexity on the whole space. -/
lemma jensen_inequality_of_convexFunctionOn_univ {n : Nat} {f : (Fin n → Real) → EReal}
    (hf : ConvexFunctionOn (Set.univ) f) (hnotbot : ∀ x, f x ≠ ⊥) :
    ∀ m : Nat, ∀ w : Fin m → Real, ∀ x : Fin m → (Fin n → Real),
      (∀ i, 0 ≤ w i) → (Finset.univ.sum (fun i => w i) = 1) →
        f (Finset.univ.sum (fun i => w i • x i)) ≤
          Finset.univ.sum (fun i => ((w i : Real) : EReal) * f (x i)) := by
  classical
  intro m
  induction m with
  | zero =>
      intro w x hw hsum
      simp at hsum
  | succ m ih =>
      intro w x hw hsum
      let t : Real := w 0
      have ht : t = w 0 := rfl
      have ht0 : 0 ≤ t := by simpa [t] using hw 0
      have hsum_succ : t + ∑ i : Fin m, w (Fin.succ i) = 1 := by
        simpa [t, Fin.sum_univ_succ] using hsum
      by_cases ht_zero : t = 0
      · have hsum_tail : (∑ i : Fin m, w (Fin.succ i)) = 1 := by
          linarith [hsum_succ, ht_zero]
        have hw' : ∀ i : Fin m, 0 ≤ w (Fin.succ i) := by
          intro i; exact hw _
        have hih :=
          ih (w := fun i => w (Fin.succ i)) (x := fun i => x (Fin.succ i)) hw' hsum_tail
        simpa [t, ht_zero, Fin.sum_univ_succ] using hih
      · by_cases ht_one : t = 1
        · have h0 : w 0 = 1 := by simpa [t] using ht_one
          have htail_zero :
              ∀ i : Fin m, w (Fin.succ i) = 0 :=
            tail_weights_zero_of_head_eq_one (w := w) hw hsum h0
          have hsum_x :
              (∑ i : Fin (m + 1), w i • x i) = x 0 := by
            simp [Fin.sum_univ_succ, h0, htail_zero]
          have hsum_f :
              (∑ i : Fin (m + 1), ((w i : Real) : EReal) * f (x i)) = f (x 0) := by
            simp [Fin.sum_univ_succ, h0, htail_zero]
          simp [hsum_x, hsum_f]
        · have htail_nonneg : 0 ≤ ∑ i : Fin m, w (Fin.succ i) := by
            refine Finset.sum_nonneg ?_
            intro i hi
            exact hw _
          have ht_le1 : t ≤ 1 := by
            linarith [hsum_succ, htail_nonneg]
          have ht_pos : 0 < t := by
            exact lt_of_le_of_ne ht0 (Ne.symm ht_zero)
          have ht_lt1 : t < 1 := by
            exact lt_of_le_of_ne ht_le1 ht_one
          have hne : (1 - t) ≠ 0 := by
            linarith [ht_lt1]
          have ht1_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
          let w' : Fin m → Real := fun i => w (Fin.succ i) / (1 - t)
          let x' : Fin m → (Fin n → Real) := fun i => x (Fin.succ i)
          have hsum_tail : (∑ i : Fin m, w (Fin.succ i)) = 1 - t := by
            linarith [hsum_succ]
          have hsum_w' : (∑ i : Fin m, w' i) = 1 := by
            have hsum_w' :
                (∑ i : Fin m, w' i) =
                  (∑ i : Fin m, w (Fin.succ i)) / (1 - t) := by
              simpa [w'] using
                (Finset.sum_div (s := Finset.univ)
                    (f := fun i : Fin m => w (Fin.succ i)) (a := 1 - t)).symm
            calc
              (∑ i : Fin m, w' i) =
                  (∑ i : Fin m, w (Fin.succ i)) / (1 - t) := hsum_w'
              _ = (1 - t) / (1 - t) := by simp [hsum_tail]
              _ = (1 : Real) := by simp [hne]
          have hw' : ∀ i : Fin m, 0 ≤ w' i := by
            intro i
            exact div_nonneg (hw _) (le_of_lt ht1_pos)
          have hih := ih (w := w') (x := x') hw' hsum_w'
          have hcoeff : ∀ i : Fin m, w (Fin.succ i) = (1 - t) * w' i := by
            intro i
            calc
              w (Fin.succ i) = (1 - t) * (w (Fin.succ i) / (1 - t)) := by
                field_simp [hne]
              _ = (1 - t) * w' i := by rfl
          have hsum_x :
              (∑ i : Fin (m + 1), w i • x i) =
                (1 - t) • (∑ i : Fin m, w' i • x' i) + t • x 0 := by
            have htail :
                (∑ i : Fin m, w (Fin.succ i) • x (Fin.succ i)) =
                  (1 - t) • (∑ i : Fin m, w' i • x' i) := by
              calc
                (∑ i : Fin m, w (Fin.succ i) • x (Fin.succ i)) =
                    ∑ i : Fin m, (1 - t) • (w' i • x' i) := by
                      refine Finset.sum_congr rfl ?_
                      intro i hi
                      simp [x', hcoeff i, smul_smul]
                _ = (1 - t) • (∑ i : Fin m, w' i • x' i) := by
                      simpa using
                        (Finset.smul_sum (s := Finset.univ)
                            (f := fun i : Fin m => w' i • x' i) (r := 1 - t)).symm
            calc
              (∑ i : Fin (m + 1), w i • x i) =
                  w 0 • x 0 + ∑ i : Fin m, w (Fin.succ i) • x (Fin.succ i) := by
                    simp [Fin.sum_univ_succ]
              _ = t • x 0 + (1 - t) • (∑ i : Fin m, w' i • x' i) := by
                    rw [← ht, htail]
              _ = (1 - t) • (∑ i : Fin m, w' i • x' i) + t • x 0 := by
                    ac_rfl
          have hsum_f :
              (∑ i : Fin (m + 1), ((w i : Real) : EReal) * f (x i)) =
                ((1 - t : Real) : EReal) *
                    (∑ i : Fin m, ((w' i : Real) : EReal) * f (x' i)) +
                  ((t : Real) : EReal) * f (x 0) := by
            have hmul :
                ((1 - t : Real) : EReal) *
                    (∑ i : Fin m, ((w' i : Real) : EReal) * f (x' i)) =
                  ∑ i : Fin m,
                    ((1 - t : Real) : EReal) * (((w' i : Real) : EReal) * f (x' i)) := by
              have hnonneg : (0 : EReal) ≤ ((1 - t : Real) : EReal) := by
                exact (EReal.coe_nonneg.mpr (sub_nonneg.mpr ht_le1))
              exact
                EReal.mul_finset_sum_of_nonneg_of_ne_top
                  ((1 - t : Real) : EReal) hnonneg (EReal.coe_ne_top _) Finset.univ _
            have htail :
                (∑ i : Fin m, ((w (Fin.succ i) : Real) : EReal) * f (x (Fin.succ i))) =
                  ((1 - t : Real) : EReal) *
                    (∑ i : Fin m, ((w' i : Real) : EReal) * f (x' i)) := by
              calc
                (∑ i : Fin m, ((w (Fin.succ i) : Real) : EReal) * f (x (Fin.succ i))) =
                    ∑ i : Fin m,
                      ((1 - t : Real) : EReal) * (((w' i : Real) : EReal) * f (x' i)) := by
                      refine Finset.sum_congr rfl ?_
                      intro i hi
                      simp [x', hcoeff i, EReal.coe_mul, mul_assoc]
                _ =
                    ((1 - t : Real) : EReal) *
                      (∑ i : Fin m, ((w' i : Real) : EReal) * f (x' i)) := by
                      simpa using hmul.symm
            calc
              (∑ i : Fin (m + 1), ((w i : Real) : EReal) * f (x i)) =
                  ((w 0 : Real) : EReal) * f (x 0) +
                    ∑ i : Fin m, ((w (Fin.succ i) : Real) : EReal) * f (x (Fin.succ i)) := by
                      simp [Fin.sum_univ_succ]
              _ = ((t : Real) : EReal) * f (x 0) +
                    ((1 - t : Real) : EReal) *
                      (∑ i : Fin m, ((w' i : Real) : EReal) * f (x' i)) := by
                      rw [← ht, htail]
              _ =
                    ((1 - t : Real) : EReal) *
                      (∑ i : Fin m, ((w' i : Real) : EReal) * f (x' i)) +
                      ((t : Real) : EReal) * f (x 0) := by
                      simp [add_comm]
          have hsegment :=
            (convexFunctionOn_iff_segment_inequality (C := Set.univ) (f := f)
                (hC := convex_univ) (hnotbot := by
                  intro x hx; simpa using hnotbot x)).1 hf
          have hmul :
              ((1 - t : Real) : EReal) * f (∑ i : Fin m, w' i • x' i) ≤
                ((1 - t : Real) : EReal) *
                  (∑ i : Fin m, ((w' i : Real) : EReal) * f (x' i)) := by
            have hnonneg : (0 : EReal) ≤ ((1 - t : Real) : EReal) := by
              exact (EReal.coe_nonneg.mpr (sub_nonneg.mpr ht_le1))
            exact mul_le_mul_of_nonneg_left hih hnonneg
          calc
            f (∑ i : Fin (m + 1), w i • x i) =
                f ((1 - t) • (∑ i : Fin m, w' i • x' i) + t • x 0) := by
                  rw [hsum_x]
            _ ≤
                ((1 - t : Real) : EReal) * f (∑ i : Fin m, w' i • x' i) +
                  ((t : Real) : EReal) * f (x 0) := by
                  simpa using
                    hsegment (∑ i : Fin m, w' i • x' i) (by simp) (x 0) (by simp) t ht_pos ht_lt1
            _ ≤
                ((1 - t : Real) : EReal) *
                  (∑ i : Fin m, ((w' i : Real) : EReal) * f (x' i)) +
                  ((t : Real) : EReal) * f (x 0) := by
                  exact add_le_add hmul le_rfl
            _ = ∑ i : Fin (m + 1), ((w i : Real) : EReal) * f (x i) := by
                  rw [← hsum_f]

/-- Jensen inequality for `m = 2` yields the segment inequality. -/
private lemma segment_inequality_of_jensen {n : Nat} {f : (Fin n → Real) → EReal}
    (hjensen :
      ∀ m : Nat, ∀ w : Fin m → Real, ∀ x : Fin m → (Fin n → Real),
        (∀ i, 0 ≤ w i) → (Finset.univ.sum (fun i => w i) = 1) →
          f (Finset.univ.sum (fun i => w i • x i)) ≤
            Finset.univ.sum (fun i => ((w i : Real) : EReal) * f (x i))) :
    ∀ x y : (Fin n → Real), ∀ t : Real, 0 < t → t < 1 →
      f ((1 - t) • x + t • y) ≤
        ((1 - t : Real) : EReal) * f x + ((t : Real) : EReal) * f y := by
  classical
  intro x y t ht0 ht1
  let w : Fin 2 → Real := fun i => if i = 0 then 1 - t else t
  let z : Fin 2 → (Fin n → Real) := fun i => if i = 0 then x else y
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    fin_cases i <;> simp [w, ht0.le, sub_nonneg.mpr ht1.le]
  have hsum : (∑ i : Fin 2, w i) = 1 := by
    simp [w, Fin.sum_univ_two]
  have h := hjensen 2 w z hw (by simpa using hsum)
  simpa [w, z, Fin.sum_univ_two] using h

/-- Let `f` be a function from `R^n` to
`(-∞, +∞]`. Then `f` is convex iff
`f (lambda_1 x_1 + ... + lambda_m x_m) ≤ lambda_1 f x_1 + ... + lambda_m f x_m`
whenever `lambda_1, ..., lambda_m ≥ 0` and `lambda_1 + ... + lambda_m = 1`. -/
theorem convexFunctionOn_univ_iff_jensen_inequality {n : Nat}
    (f : (Fin n → Real) → EReal) (hnotbot : ∀ x, f x ≠ ⊥) :
    ConvexFunctionOn (Set.univ) f ↔
      ∀ m : Nat, ∀ w : Fin m → Real, ∀ x : Fin m → (Fin n → Real),
        (∀ i, 0 ≤ w i) → (Finset.univ.sum (fun i => w i) = 1) →
          f (Finset.univ.sum (fun i => w i • x i)) ≤
            Finset.univ.sum (fun i => ((w i : Real) : EReal) * f (x i)) := by
  constructor
  · intro hf
    exact jensen_inequality_of_convexFunctionOn_univ (f := f) hf hnotbot
  · intro hjensen
    refine (convexFunctionOn_iff_segment_inequality (C := Set.univ) (f := f)
      (hC := convex_univ) (hnotbot := by intro x hx; simpa using hnotbot x)).2 ?_
    intro x _ y _ t ht0 ht1
    simpa using (segment_inequality_of_jensen (f := f) hjensen x y t ht0 ht1)

/-- An affine function on `S` is a function which is finite,
convex, and concave. -/
def AffineFunctionOn {n : Nat} (S : Set (Fin n -> Real)) (f : (Fin n -> Real) -> EReal) :
    Prop :=
  (∀ x ∈ S, f x ≠ ⊥ ∧ f x ≠ ⊤) ∧
    ConvexFunctionOn S f ∧
    Convex ℝ {p : Prod (Fin n -> Real) Real | p.1 ∈ S ∧ ((p.2 : EReal) <= f p.1)}

/-- Lift real convexity to `ConvexFunctionOn` for finite-valued functions. -/
lemma convexFunctionOn_of_convexOn_real {n : Nat} {S : Set (Fin n → ℝ)}
    {g : (Fin n → ℝ) → ℝ} (hg : ConvexOn ℝ S g) :
    ConvexFunctionOn S (fun x => (g x : EReal)) := by
  unfold ConvexFunctionOn
  simpa [epigraph, EReal.coe_le_coe_iff] using!
    (hg.convex_epigraph : Convex ℝ {p : (Fin n → ℝ) × ℝ | p.1 ∈ S ∧ g p.1 ≤ p.2})

/-- Extending by `⊤` outside a convex domain preserves convexity on `Set.univ`. -/
lemma convexFunctionOn_univ_if_top {n : Nat} {C : Set (Fin n → ℝ)}
    {g : (Fin n → ℝ) → ℝ} (hg : ConvexOn ℝ C g) :
    ConvexFunctionOn Set.univ (fun x => by
      classical
      exact if x ∈ C then (g x : EReal) else (⊤ : EReal)) := by
  classical
  have hconv : ConvexFunctionOn C (fun x => (g x : EReal)) :=
    convexFunctionOn_of_convexOn_real (S := C) hg
  unfold ConvexFunctionOn at hconv ⊢
  have hset :
      epigraph Set.univ (fun x => if x ∈ C then (g x : EReal) else (⊤ : EReal)) =
        epigraph C (fun x => (g x : EReal)) := by
    ext p; by_cases hp : p.1 ∈ C
    · constructor
      · intro h
        have h' : Set.univ p.1 ∧ (g p.1 : EReal) ≤ (p.2 : EReal) := by
          simpa [epigraph, hp] using h
        exact ⟨hp, h'.2⟩
      · intro h
        have hle : (if p.1 ∈ C then (g p.1 : EReal) else ⊤) ≤ (p.2 : EReal) := by
          simpa [hp] using h.2
        exact ⟨Set.mem_univ p.1, hle⟩
    · constructor
      · intro h
        have h' : Set.univ p.1 ∧
            (if p.1 ∈ C then (g p.1 : EReal) else ⊤) ≤ (p.2 : EReal) := by
          simpa [epigraph] using h
        have hle : (⊤ : EReal) ≤ (p.2 : EReal) := by
          simpa [ite_eq_right hp] using h'.2
        have htop : (p.2 : EReal) = ⊤ := top_le_iff.mp hle
        exact (EReal.coe_ne_top _ htop).elim
      · intro h
        exact (hp h.1).elim
  simpa [hset] using hconv

/-- The effective domain of an extended-real-valued function `f` on `S` is the first
projection of its real-height epigraph. It consists of the points `x ∈ S` with `f x < ⊤`. -/
def effectiveDomain {n : Nat} (S : Set (Fin n -> Real)) (f : (Fin n -> Real) -> EReal) :
    Set (Fin n -> Real) :=
  {x | ∃ μ : Real, (x, μ) ∈ epigraph S f}

/-- The affine dimension of the effective domain is the dimension of the
direction of its affine span. -/
noncomputable def effectiveDomainAffineDim {n : Nat} (S : Set (Fin n -> Real))
    (f : (Fin n -> Real) -> EReal) :
    Nat :=
  Module.finrank ℝ (affineSpan ℝ (effectiveDomain S f)).direction

/-- The effective domain on `S` consists of its points where the function is below top. -/
lemma effectiveDomain_eq {n : Nat} (S : Set (Fin n -> Real)) (f : (Fin n -> Real) -> EReal) :
    effectiveDomain S f = {x | x ∈ S ∧ f x < (⊤ : EReal)} := by
  ext x; constructor
  · intro hx
    rcases hx with ⟨μ, hμ⟩
    refine ⟨hμ.1, ?_⟩
    have hne : f x ≠ (⊤ : EReal) := by
      intro htop
      have htop_le : (⊤ : EReal) ≤ (μ : EReal) := by
        simpa [htop] using hμ.2
      exact (EReal.coe_ne_top μ) ((top_le_iff).1 htop_le)
    exact (lt_top_iff_ne_top).2 hne
  · intro hx
    rcases hx with ⟨hxS, hlt⟩
    have hne : f x ≠ (⊤ : EReal) := (lt_top_iff_ne_top).1 hlt
    refine ⟨(f x).toReal, ?_⟩
    refine And.intro hxS ?_
    simpa using (EReal.le_coe_toReal (x := f x) hne)

/-- On the whole coordinate space, the epigraph effective domain is the set where
the function value is strictly below positive infinity. -/
theorem effectiveDomain_univ_eq_effective_domain {n : ℕ} (f : (Fin n → ℝ) → EReal) :
    effectiveDomain Set.univ f = effective_domain f := by
  rw [effectiveDomain_eq]
  ext x
  simp [effective_domain]

/-- Points outside the effective domain on `univ` must take value `⊤`. -/
lemma not_mem_effectiveDomain_univ_imp_eq_top {n : Nat}
    {f : (Fin n → Real) → EReal} {x : Fin n → Real}
    (hx : x ∉ effectiveDomain (Set.univ : Set (Fin n → Real)) f) :
    f x = (⊤ : EReal) := by
  classical
  by_contra hne
  have hlt : f x < (⊤ : EReal) := (lt_top_iff_ne_top).2 hne
  have hxmem :
      x ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f := by
    have hx' :
        x ∈ {x | x ∈ (Set.univ : Set (Fin n → Real)) ∧ f x < (⊤ : EReal)} :=
      ⟨by simp, hlt⟩
    simpa [effectiveDomain_eq] using hx'
  exact hx hxmem

/-- The effective domain is the projection of the epigraph onto the first coordinate. -/
lemma effectiveDomain_eq_image_fst {n : Nat} (S : Set (Fin n -> Real))
    (f : (Fin n -> Real) -> EReal) :
    effectiveDomain S f =
      (LinearMap.fst ℝ (Fin n -> Real) Real) '' epigraph S f := by
  ext x; constructor
  · intro hx
    rcases hx with ⟨μ, hμ⟩
    refine ⟨(x, μ), hμ, ?_⟩
    simp
  · intro hx
    rcases hx with ⟨p, hp, rfl⟩
    refine ⟨p.2, ?_⟩
    simpa using hp

/-- The image of the epigraph under the first projection is convex. -/
lemma convex_image_fst_epigraph {n : Nat} {S : Set (Fin n -> Real)}
    {f : (Fin n -> Real) -> EReal} (hf : ConvexFunctionOn S f) :
    Convex ℝ ((LinearMap.fst ℝ (Fin n -> Real) Real) '' epigraph S f) := by
  have hconv : Convex ℝ (epigraph S f) := by
    simpa [ConvexFunctionOn] using hf
  simpa using hconv.linear_image (LinearMap.fst ℝ (Fin n -> Real) Real)

/-- The effective domain of a convex function on `S` is a convex set in `ℝ^n`. -/
lemma effectiveDomain_convex {n : Nat} {S : Set (Fin n -> Real)}
    {f : (Fin n -> Real) -> EReal} (hf : ConvexFunctionOn S f) :
    Convex ℝ (effectiveDomain S f) := by
  have hconv :
      Convex ℝ ((LinearMap.fst ℝ (Fin n -> Real) Real) '' epigraph S f) :=
    convex_image_fst_epigraph (S := S) (f := f) hf
  simpa [effectiveDomain_eq_image_fst] using hconv

/-- The effective domain is contained in the original set. -/
lemma effectiveDomain_subset {n : Nat} (S : Set (Fin n -> Real))
    (f : (Fin n -> Real) -> EReal) :
    effectiveDomain S f ⊆ S := by
  intro x hx
  rcases hx with ⟨μ, hμ⟩
  exact hμ.1

/-- The epigraph is unchanged by restricting to the effective domain. -/
lemma epigraph_effectiveDomain_eq {n : Nat} (S : Set (Fin n -> Real))
    (f : (Fin n -> Real) -> EReal) :
    epigraph (effectiveDomain S f) f = epigraph S f := by
  ext p; constructor
  · intro hp
    rcases hp with ⟨hp_dom, hp_le⟩
    have hp_S : S p.1 := (effectiveDomain_subset (S := S) (f := f)) hp_dom
    exact And.intro hp_S hp_le
  · intro hp
    rcases hp with ⟨hp_S, hp_le⟩
    have hp_dom : p.1 ∈ effectiveDomain S f := by
      refine ⟨p.2, ?_⟩
      exact And.intro hp_S hp_le
    exact And.intro hp_dom hp_le

/-- A function is convex on `S` exactly when it is convex on its effective domain.
The epigraph depends only on this restriction. -/
lemma convexFunctionOn_iff_convexFunctionOn_effectiveDomain {n : Nat}
    (S : Set (Fin n -> Real)) (f : (Fin n -> Real) -> EReal) :
    ConvexFunctionOn S f ↔ ConvexFunctionOn (effectiveDomain S f) f := by
  simp [ConvexFunctionOn, epigraph_effectiveDomain_eq]

/-- The constant `⊤` function is convex on any set. -/
lemma convexFunctionOn_const_top {n : Nat} (C : Set (Fin n -> Real)) :
    ConvexFunctionOn C (fun _ => (⊤ : EReal)) := by
  have h_empty :
      epigraph C (fun _ => (⊤ : EReal)) = (∅ : Set ((Fin n -> Real) × Real)) := by
    ext p; constructor
    · intro hp
      rcases hp with ⟨_, hp⟩
      exact (not_top_le_coe p.2 hp).elim
    · intro hp; cases hp
  simpa [ConvexFunctionOn, h_empty] using
    (convex_empty : Convex ℝ (∅ : Set ((Fin n -> Real) × Real)))

/-- The effective domain of the constant `⊤` function is empty. -/
lemma effectiveDomain_const_top {n : Nat} (C : Set (Fin n -> Real)) :
    effectiveDomain C (fun _ => (⊤ : EReal)) = (∅ : Set (Fin n -> Real)) := by
  rw [effectiveDomain_eq]
  simp

/-- On a nonempty constraint set `C`, convex functions need not all have effective domain `C`.
The everywhere-top function has empty effective domain. -/
lemma not_forall_effectiveDomain_eq_of_nonempty {n : Nat} (C : Set (Fin n -> Real))
    (hC : Set.Nonempty C) :
    ¬ (∀ f : (Fin n -> Real) → EReal, ConvexFunctionOn C f → effectiveDomain C f = C) := by
  intro hforall
  have hdom :
      effectiveDomain C (fun _ => (⊤ : EReal)) = C :=
    hforall (fun _ => (⊤ : EReal)) (convexFunctionOn_const_top (C := C))
  have h_empty :
      effectiveDomain C (fun _ => (⊤ : EReal)) = (∅ : Set (Fin n → Real)) :=
    effectiveDomain_const_top (C := C)
  exact hC.ne_empty (hdom.symm.trans h_empty)

/-- On the whole coordinate space, the restricted epigraph equals the real-height epigraph. -/
theorem epigraph_univ_eq_realEpigraph {n : Nat} (f : (Fin n → ℝ) → EReal) :
    epigraph Set.univ f = realEpigraph f := by
  ext p
  constructor
  · intro hp
    exact hp.2
  · intro hp
    exact ⟨Set.mem_univ p.1, hp⟩

/-- Convexity on the whole coordinate space agrees with convexity of the real-height epigraph. -/
theorem convexFunctionOn_univ_iff_is_convex_function {n : Nat}
    (f : (Fin n → ℝ) → EReal) :
    ConvexFunctionOn Set.univ f ↔ is_convex_function f := by
  simp only [ConvexFunctionOn, epigraph_univ_eq_realEpigraph, realEpigraph,
    is_convex_function]

/-- The epigraph is nonempty iff the effective domain is nonempty. -/
lemma nonempty_epigraph_iff_nonempty_effectiveDomain {n : Nat}
    (S : Set (Fin n -> Real)) (f : (Fin n -> Real) -> EReal) :
    Set.Nonempty (epigraph S f) ↔ Set.Nonempty (effectiveDomain S f) := by
  constructor
  · intro h
    rcases h with ⟨p, hp⟩
    exact ⟨p.1, ⟨p.2, by simpa using hp⟩⟩
  · intro h
    rcases h with ⟨x, hx⟩
    rcases hx with ⟨μ, hμ⟩
    exact ⟨(x, μ), hμ⟩

/-- Points in the effective domain have value different from `⊤`. -/
lemma mem_effectiveDomain_imp_ne_top {n : Nat} {S : Set (Fin n -> Real)}
    {f : (Fin n -> Real) -> EReal} {x : Fin n -> Real} :
    x ∈ effectiveDomain S f → f x ≠ (⊤ : EReal) := by
  rw [effectiveDomain_eq]
  intro hx
  exact ne_of_lt hx.2

/-- Points in `S` outside the effective domain cannot take value `⊥`. -/
lemma not_mem_effectiveDomain_imp_ne_bot {n : Nat} {S : Set (Fin n -> Real)}
    {f : (Fin n -> Real) -> EReal} {x : Fin n -> Real} (hxS : x ∈ S)
    (hx : x ∉ effectiveDomain S f) : f x ≠ (⊥ : EReal) := by
  rw [effectiveDomain_eq] at hx
  intro hbot
  exact hx ⟨hxS, hbot.symm ▸ bot_lt_top⟩

/-- Membership in the epigraph over `Set.univ` is just the inequality. -/
lemma mem_epigraph_univ_iff {n : Nat} {f : (Fin n → Real) → EReal}
    {x : Fin n → Real} {μ : Real} :
    ((x, μ) ∈ epigraph (Set.univ) f) ↔ f x ≤ (μ : EReal) := by
  exact ⟨And.right, fun h => ⟨Set.mem_univ x, h⟩⟩

/-- A convex extended-real-valued function on `S` has a convex real-height epigraph. -/
lemma convex_epigraph_of_convexFunctionOn {n : Nat} {S : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → EReal} (hf : ConvexFunctionOn S f) :
    Convex ℝ (epigraph S f) :=
  hf

/-- The intersection of the real-height epigraphs of convex functions on a common domain
is convex. -/
lemma convex_iInter_epigraph {n : Nat} {ι : Sort _} {S : Set (Fin n → ℝ)}
    {f : ι → (Fin n → ℝ) → EReal} (hf : ∀ i, ConvexFunctionOn S (f i)) :
    Convex ℝ (⋂ i, epigraph S (f i)) :=
  convex_iInter fun i => convex_epigraph_of_convexFunctionOn (hf i)

/-- On the whole coordinate space, the real-height epigraph of a pointwise supremum
is the intersection of the epigraphs of the functions. -/
lemma epigraph_iSup_eq_iInter_univ {n : Nat} {ι : Sort _}
    {f : ι → (Fin n → ℝ) → EReal} :
    epigraph Set.univ (fun x => ⨆ i, f i x) = ⋂ i, epigraph Set.univ (f i) := by
  ext ⟨x, μ⟩
  simp only [mem_epigraph_univ_iff, Set.mem_iInter, iSup_le_iff]

/-- The pointwise supremum of any family of extended-real-valued convex functions on
the whole coordinate space is convex. -/
theorem convexFunctionOn_iSup {n : Nat} {ι : Sort _}
    {f : ι → (Fin n → ℝ) → EReal}
    (hf : ∀ i, ConvexFunctionOn (S := Set.univ) (f i)) :
    ConvexFunctionOn (S := Set.univ) (fun x => ⨆ i, f i x) := by
  unfold ConvexFunctionOn
  rw [epigraph_iSup_eq_iInter_univ]
  exact convex_iInter_epigraph hf

/-- For a real-valued function, coercion to `EReal` is finite everywhere, hence its effective
domain over `univ` is `univ`. -/
lemma effectiveDomain_univ_coe_real {n : Nat} (f : (Fin n → Real) → Real) :
    effectiveDomain (Set.univ : Set (Fin n → Real)) (fun x => (f x : EReal)) = Set.univ := by
  ext x
  constructor
  · intro hx
    simp
  · intro hx
    simp [effectiveDomain_eq, lt_top_iff_ne_top]

open scoped BigOperators

/-- For a convex extended-real function on the whole coordinate space and nonnegative
weights summing to one, the value at the affine combination is bounded by the same weighted sum
of any real upper bounds on the point values. -/
lemma ConvexFunctionOn.le_affineCombination_real {n : ℕ} {ι : Type*}
    {f : (Fin n → Real) → EReal} (hf : ConvexFunctionOn (Set.univ : Set (Fin n → Real)) f)
    (s : Finset ι) (x : ι → Fin n → Real) (μ w : ι → Real)
    (hμ : ∀ i ∈ s, f (x i) ≤ (μ i : EReal)) (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : s.sum w = 1) :
    f (s.affineCombination ℝ x w) ≤ ((∑ i ∈ s, w i * μ i : Real) : EReal) := by
  have hconv : Convex ℝ (realEpigraph f) := by
    simpa only [ConvexFunctionOn, epigraph_univ_eq_realEpigraph] using hf
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
  exact ERealFunction.weighted_sum_mem_epigraph_of_convex_epigraph f hconv s w x μ hw0 hw1 hμ

/-- The `toReal` of a convex `EReal` function is convex on any convex set where it is finite. -/
lemma convexOn_toReal_on_affine_of_finite {n : Nat} {f : (Fin n → Real) → EReal}
    (hf : ConvexFunction f) {M : Set (Fin n → Real)} (hMconv : Convex ℝ M)
    (hfinite : ∀ x ∈ M, f x ≠ (⊥ : EReal) ∧ f x ≠ (⊤ : EReal)) :
    ConvexOn ℝ M (fun x => (f x).toReal) := by
  classical
  have hconv_epi_univ : Convex ℝ (epigraph (Set.univ : Set (Fin n → Real)) f) := by
    simpa [ConvexFunction, ConvexFunctionOn] using hf
  have hconv_fst :
      Convex ℝ ((LinearMap.fst ℝ (Fin n → Real) Real) ⁻¹' M) :=
    (Convex.linear_preimage (s := M) hMconv (LinearMap.fst ℝ (Fin n → Real) Real))
  have hEq :
      epigraph M f =
        ((LinearMap.fst ℝ (Fin n → Real) Real) ⁻¹' M) ∩
          epigraph (Set.univ : Set (Fin n → Real)) f := by
    ext p
    constructor
    · intro hp
      have hp' : p.1 ∈ M ∧ f p.1 ≤ (p.2 : EReal) := by
        simpa [epigraph] using! hp
      refine ⟨?_, ?_⟩
      · simpa using hp'.1
      · change (p.1 ∈ (Set.univ : Set (Fin n → Real)) ∧ f p.1 ≤ (p.2 : EReal))
        exact ⟨by simp, hp'.2⟩
    · rintro ⟨hpM, hpE⟩
      have hpE' : f p.1 ≤ (p.2 : EReal) := by
        rcases (by simpa [epigraph] using hpE) with ⟨_, hpE'⟩
        exact hpE'
      change (p.1 ∈ M ∧ f p.1 ≤ (p.2 : EReal))
      exact ⟨hpM, hpE'⟩
  have hconvf : ConvexFunctionOn M f := by
    have hconv_epi :
        Convex ℝ (epigraph M f) := by
      have hconv_inter :
          Convex ℝ
            (((LinearMap.fst ℝ (Fin n → Real) Real) ⁻¹' M) ∩
              epigraph (Set.univ : Set (Fin n → Real)) f) :=
        hconv_fst.inter hconv_epi_univ
      simpa [hEq] using hconv_inter
    simpa [ConvexFunctionOn] using hconv_epi
  have hnotbot : ∀ x ∈ M, f x ≠ (⊥ : EReal) := by
    intro x hx
    exact (hfinite x hx).1
  have hseg :=
    (convexFunctionOn_iff_segment_inequality (C := M) (f := f) hMconv hnotbot).1 hconvf
  refine (convexOn_iff_forall_pos).2 ?_
  refine ⟨hMconv, ?_⟩
  intro x hx y hy a b ha hb hab
  have hb_lt : b < 1 := by linarith
  have ha_eq : a = 1 - b := by linarith
  have hseg' :
      f ((1 - b) • x + b • y) ≤
        ((1 - b : Real) : EReal) * f x + ((b : Real) : EReal) * f y :=
    hseg x hx y hy b hb hb_lt
  have hx' : (1 - b) • x + b • y ∈ M := by
    have h1 : 0 ≤ (1 - b) := by linarith
    have hsum : (1 - b) + b = 1 := by ring
    exact hMconv hx hy h1 hb.le hsum
  have hbot :
      f ((1 - b) • x + b • y) ≠ (⊥ : EReal) :=
    (hfinite _ hx').1
  have hfx_bot : f x ≠ (⊥ : EReal) := (hfinite x hx).1
  have hfy_bot : f y ≠ (⊥ : EReal) := (hfinite y hy).1
  have hfx_top : f x ≠ (⊤ : EReal) := (hfinite x hx).2
  have hfy_top : f y ≠ (⊤ : EReal) := (hfinite y hy).2
  have hfx_coe : ((f x).toReal : EReal) = f x :=
    EReal.coe_toReal hfx_top hfx_bot
  have hfy_coe : ((f y).toReal : EReal) = f y :=
    EReal.coe_toReal hfy_top hfy_bot
  have hsum :
      ((1 - b : Real) : EReal) * f x + ((b : Real) : EReal) * f y =
        (( (1 - b) * (f x).toReal + b * (f y).toReal : Real) : EReal) := by
    calc
      ((1 - b : Real) : EReal) * f x + ((b : Real) : EReal) * f y =
          ((1 - b : Real) : EReal) * ((f x).toReal : EReal) +
            ((b : Real) : EReal) * ((f y).toReal : EReal) := by
            simp [hfx_coe, hfy_coe]
      _ = (( (1 - b) * (f x).toReal : Real) : EReal) +
            ((b * (f y).toReal : Real) : EReal) := by
            simp [EReal.coe_mul]
      _ = (( (1 - b) * (f x).toReal + b * (f y).toReal : Real) : EReal) := by
            simp
  have hsum_not_top :
      ((1 - b : Real) : EReal) * f x + ((b : Real) : EReal) * f y ≠ (⊤ : EReal) := by
    rw [hsum]
    exact EReal.coe_ne_top _
  have hsum_toReal :
      (((1 - b : Real) : EReal) * f x + ((b : Real) : EReal) * f y).toReal =
        (1 - b) * (f x).toReal + b * (f y).toReal := by
    have hsum' := congrArg EReal.toReal hsum
    simpa using! hsum'
  have hineq :
      (f ((1 - b) • x + b • y)).toReal ≤
        ( (1 - b) * (f x).toReal + b * (f y).toReal ) := by
    have hsum_toReal' :
        (((1 - (b : EReal)) * f x + (b : EReal) * f y).toReal =
          (1 - b) * (f x).toReal + b * (f y).toReal) := by
      simpa [EReal.coe_sub] using hsum_toReal
    have h := EReal.toReal_le_toReal hseg' hbot hsum_not_top
    simpa [hsum_toReal'] using h
  simpa [ha_eq] using hineq

/-- The real-height epigraph of a lower semicontinuous function on a finite real coordinate space is closed. -/
lemma isClosed_epigraph_univ_of_lowerSemicontinuous {n : Nat} {f : (Fin n → Real) → EReal}
    (hf : LowerSemicontinuous f) :
    IsClosed (epigraph (S := (Set.univ : Set (Fin n → Real))) f) := by
  rw [epigraph_univ_eq_realEpigraph]
  exact hf.isClosed_real_epigraph

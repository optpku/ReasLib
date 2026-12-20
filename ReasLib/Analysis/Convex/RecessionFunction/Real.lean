/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Shu Miao, Zaiwen Wen
-/

public import ReasLib.Analysis.Convex.FunctionClosure
public import ReasLib.Analysis.Convex.RightScalarMultiple
import ReasLib.Analysis.Convex.RayOrder
import ReasLib.Topology.Order.LimitAtInfinity
public import ReasLib.Analysis.Convex.Sublinear.EReal
import ReasLib.Analysis.Convex.RecessionCone.Topology
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recession functions of real-valued functions

The recession value in direction `y` is the extended-real supremum of
`f (x + y) - f x` over base points. For a closed convex function on real
coordinate space this value is also the supremum and the limit of the
positive-step directional difference quotients along any ray in direction
`y`.

The recession function gives the least bound depending only on displacement
in inequalities of the form `f z ≤ f x + h (z - x)`. A nonpositive
recession value characterizes directions in which the function is
nonincreasing along every parallel line. The function is constant along
those lines when both opposite directions have nonpositive recession values.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Sections 8 and 10.
-/

public section

open scoped Topology

/-- The supremum of the real increments `f (x + y) - f x` over base points `x ∈ C`,
with each increment cast to `EReal` after subtraction. -/
@[expose] noncomputable def recessionIncrementSupOn {E : Type*} [Add E]
    (C : Set E) (f : E → ℝ) (y : E) : EReal :=
  sSup {r : EReal | ∃ x ∈ C, r = ((f (x + y) - f x : ℝ) : EReal)}

/-- If the real-valued function is proper convex on `C`, the set of unit-step
increments from base points in `C` is nonempty in every direction. -/
lemma diffQuotient_set_nonempty {n : Nat} {C : Set (Fin n → Real)}
    {f : (Fin n → Real) → Real}
    (hf : ProperConvexFunctionOn C (fun x => (f x : EReal))) :
    ∀ y : Fin n → Real,
      ( { r : EReal | ∃ x ∈ C, r = ((f (x + y) - f x : Real) : EReal) } ).Nonempty := by
  intro y
  rcases properConvexFunctionOn_nonempty (f := fun x => (f x : EReal)) hf with ⟨x, hx⟩
  exact ⟨((f (x + y) - f x : Real) : EReal), x, hx, rfl⟩

/-- The recession formula forces `f0_plus 0 = 0`. -/
lemma recessionFunction_zero {n : Nat} {C : Set (Fin n → Real)}
    {f : (Fin n → Real) → Real} {f0_plus : (Fin n → Real) → EReal}
    (hf : ProperConvexFunctionOn C (fun x => (f x : EReal)))
    (hf0_plus :
      ∀ y : Fin n → Real,
        f0_plus y = recessionIncrementSupOn C f y) :
    f0_plus (0 : Fin n → Real) = (0 : EReal) := by
  rcases properConvexFunctionOn_nonempty (f := fun x => (f x : EReal)) hf with ⟨x, hx⟩
  have hset :
      { r : EReal | ∃ x' ∈ C, r = ((f (x' + (0 : Fin n → Real)) - f x' : Real) : EReal) } =
        { (0 : EReal) } := by
    ext r
    constructor
    · intro hr
      rcases hr with ⟨x', hx', rfl⟩
      simp
    · intro hr
      rcases hr with rfl
      refine ⟨x, hx, ?_⟩
      simp
  calc
    f0_plus (0 : Fin n → Real)
        = sSup { r : EReal |
            ∃ x' ∈ C, r = ((f (x' + (0 : Fin n → Real)) - f x' : Real) : EReal) } := hf0_plus _
    _ = sSup ({(0 : EReal)} : Set EReal) := by
        rw [hset]
    _ = (0 : EReal) := by simp

/-- The recession formula prevents `f0_plus` from taking the value `⊥`. -/
lemma recessionFunction_ne_bot {n : Nat} {C : Set (Fin n → Real)}
    {f : (Fin n → Real) → Real} {f0_plus : (Fin n → Real) → EReal}
    (hf : ProperConvexFunctionOn C (fun x => (f x : EReal)))
    (hf0_plus :
      ∀ y : Fin n → Real,
        f0_plus y = recessionIncrementSupOn C f y) :
    ∀ y : Fin n → Real, f0_plus y ≠ (⊥ : EReal) := by
  intro y hbot
  rcases diffQuotient_set_nonempty (C := C) (f := f) hf y with ⟨r, hr⟩
  rcases hr with ⟨x, hx, rfl⟩
  have hrle :
      ((f (x + y) - f x : Real) : EReal) ≤
        sSup { r : EReal | ∃ x ∈ C, r = ((f (x + y) - f x : Real) : EReal) } :=
    le_sSup ⟨x, hx, rfl⟩
  have hsup_bot :
      sSup { r : EReal | ∃ x ∈ C, r = ((f (x + y) - f x : Real) : EReal) } =
        (⊥ : EReal) := by
    simpa [hf0_plus y, recessionIncrementSupOn] using hbot
  have hrle' :
      ((f (x + y) - f x : Real) : EReal) ≤ (⊥ : EReal) := by
    calc
      ((f (x + y) - f x : Real) : EReal) ≤
          sSup { r : EReal | ∃ x ∈ C, r = ((f (x + y) - f x : Real) : EReal) } := hrle
      _ = (⊥ : EReal) := hsup_bot
  have hbot' :
      ((f (x + y) - f x : Real) : EReal) = (⊥ : EReal) :=
    (le_bot_iff).1 hrle'
  have hne : ((f (x + y) - f x : Real) : EReal) ≠ (⊥ : EReal) := by
    simpa using (EReal.coe_ne_bot (f (x + y) - f x))
  exact hne hbot'

/-- A finite upper bound on the recession increment supremum is equivalent to the
same bound on every increment from a base point in `C`. -/
lemma recessionFunction_le_iff {n : Nat} {C : Set (Fin n → Real)}
    {f : (Fin n → Real) → Real} {f0_plus : (Fin n → Real) → EReal}
    (hf0_plus :
      ∀ y : Fin n → Real,
        f0_plus y = recessionIncrementSupOn C f y) :
    ∀ y : Fin n → Real, ∀ v : Real,
      f0_plus y ≤ (v : EReal) ↔
        ∀ x ∈ C, ((f (x + y) - f x : Real) : EReal) ≤ (v : EReal) := by
  intro y v
  constructor
  · intro hle x hx
    have hle' :
        ((f (x + y) - f x : Real) : EReal) ≤
          sSup { r : EReal | ∃ x ∈ C, r = ((f (x + y) - f x : Real) : EReal) } :=
      le_sSup ⟨x, hx, rfl⟩
    have hle'' :
        sSup { r : EReal | ∃ x ∈ C, r = ((f (x + y) - f x : Real) : EReal) } ≤
          (v : EReal) := by
      simpa [hf0_plus y, recessionIncrementSupOn] using hle
    exact le_trans hle' hle''
  · intro h
    have hsup :
        sSup { r : EReal | ∃ x ∈ C, r = ((f (x + y) - f x : Real) : EReal) } ≤
          (v : EReal) := by
      refine sSup_le ?_
      intro r hr
      rcases hr with ⟨x, hx, rfl⟩
      exact h x hx
    simpa [hf0_plus y, recessionIncrementSupOn] using hsup

/-- The epigraph of the recession function is nonempty, witnessed at the origin. -/
lemma recessionFunction_epigraph_nonempty {n : Nat} {C : Set (Fin n → Real)}
    {f : (Fin n → Real) → Real} {f0_plus : (Fin n → Real) → EReal}
    (hf : ProperConvexFunctionOn C (fun x => (f x : EReal)))
    (hf0_plus :
      ∀ y : Fin n → Real,
        f0_plus y = recessionIncrementSupOn C f y) :
    Set.Nonempty (epigraph (Set.univ : Set (Fin n → Real)) f0_plus) := by
  refine ⟨((0 : Fin n → Real), (0 : Real)), ?_⟩
  have hzero :
      f0_plus (0 : Fin n → Real) = (0 : EReal) :=
    recessionFunction_zero (C := C) (f := f) (f0_plus := f0_plus) hf hf0_plus
  have hle : f0_plus (0 : Fin n → Real) ≤ (0 : EReal) := by
    simp [hzero]
  exact (mem_epigraph_univ_iff).2 hle

/-- A convex real function with bounded unit increments along `y` has bounded increments at all
positive scales. -/
lemma recessionFunction_ray_bound_real {n : Nat} {C : Set (Fin n → Real)}
    {f : (Fin n → Real) → Real} (hC : C = Set.univ)
    (hf : ProperConvexFunctionOn C (fun x => (f x : EReal))) :
    ∀ {y : Fin n → Real} {v : Real},
      (∀ x, f (x + y) - f x ≤ v) →
      ∀ t > 0, ∀ x, f (x + t • y) - f x ≤ t * v := by
  classical
  intro y v hstep t ht x
  have hstep_nat : ∀ n : Nat, ∀ x, f (x + (n : Real) • y) - f x ≤ (n : Real) * v := by
    intro n
    induction n with
    | zero =>
        intro x
        simp
    | succ n hn =>
        intro x
        have hstep' : f (x + (n : Real) • y + y) - f (x + (n : Real) • y) ≤ v := by
          simpa [add_assoc] using hstep (x + (n : Real) • y)
        have hxy : x + (n : Real) • y + y = x + ((n + 1 : Nat) : Real) • y := by
          ext i
          simp [Nat.cast_add, Nat.cast_one, add_assoc, add_mul]
        have hsum :
            f (x + ((n + 1 : Nat) : Real) • y) - f x =
              (f (x + (n : Real) • y) - f x) +
                (f (x + ((n + 1 : Nat) : Real) • y) - f (x + (n : Real) • y)) := by
          ring
        calc
          f (x + ((n + 1 : Nat) : Real) • y) - f x
              = (f (x + (n : Real) • y) - f x) +
                  (f (x + ((n + 1 : Nat) : Real) • y) - f (x + (n : Real) • y)) := hsum
          _ ≤ (n : Real) * v + v := by
            have hn' := hn x
            have hstep'' :
                f (x + ((n + 1 : Nat) : Real) • y) - f (x + (n : Real) • y) ≤ v := by
              simpa [hxy] using hstep'
            exact add_le_add hn' hstep''
          _ = ((n : Real) + 1) * v := by ring
          _ = ((n + 1 : Nat) : Real) * v := by
            simp [Nat.cast_add, Nat.cast_one]
  obtain ⟨m, hm⟩ := exists_nat_ge t
  have hm0 : 0 < (m : Real) := lt_of_lt_of_le ht hm
  have hs0 : 0 ≤ t / (m : Real) := by
    have hm0' : 0 ≤ (m : Real) := le_of_lt hm0
    exact div_nonneg (le_of_lt ht) hm0'
  have hs1 : t / (m : Real) ≤ 1 := by
    have hm0' : 0 < (m : Real) := hm0
    have : t ≤ (1 : Real) * (m : Real) := by simpa [one_mul] using hm
    exact (div_le_iff₀ hm0').2 this
  have hconv :
      ConvexOn ℝ (Set.univ : Set (Fin n → Real)) f :=
    convexOn_real_of_convexFunctionOn_ereal_univ (C := C) (f := f) hC hf
  set s : Real := t / (m : Real) with hs
  have hs0' : 0 ≤ s := by simpa [hs] using hs0
  have hs1' : s ≤ 1 := by simpa [hs] using hs1
  have hconvineq :
      f ((1 - s) • x + s • (x + (m : Real) • y)) ≤
        (1 - s) * f x + s * f (x + (m : Real) • y) := by
    have hconv' :=
      hconv.2 (x := x) (y := x + (m : Real) • y) (by simp) (by simp)
    exact hconv' (a := 1 - s) (b := s) (by linarith [hs1']) hs0' (by ring)
  have hm0' : (m : Real) ≠ 0 := ne_of_gt hm0
  have hsn : s * (m : Real) = t := by
    calc
      s * (m : Real) = (t / (m : Real)) * (m : Real) := by simp [hs]
      _ = t := by field_simp [hm0']
  have hlin : (1 - s) • x + (s • x + s • (m : Real) • y) = x + t • y := by
    rw [← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul, hsn]
  have hineq :
      f (x + t • y) ≤ (1 - s) * f x + s * f (x + (m : Real) • y) := by
    rw [smul_add, hlin] at hconvineq
    exact hconvineq
  have hineq' :
      f (x + t • y) ≤ f x + s * (f (x + (m : Real) • y) - f x) := by
    calc
      f (x + t • y) ≤ (1 - s) * f x + s * f (x + (m : Real) • y) := hineq
      _ = f x + s * (f (x + (m : Real) • y) - f x) := by ring
  have hdiff :
      f (x + t • y) - f x ≤ s * (f (x + (m : Real) • y) - f x) := by
    exact (sub_le_iff_le_add).2 (by simpa [add_comm, add_left_comm, add_assoc] using hineq')
  have hbound_n : f (x + (m : Real) • y) - f x ≤ (m : Real) * v := hstep_nat m x
  have hdiff' : f (x + t • y) - f x ≤ s * ((m : Real) * v) := by
    have hmul := mul_le_mul_of_nonneg_left hbound_n hs0'
    exact le_trans hdiff hmul
  calc
    f (x + t • y) - f x ≤ s * ((m : Real) * v) := hdiff'
    _ = (s * (m : Real)) * v := by ring
    _ = t * v := by simp [hsn]

/-- For a proper convex real function on the whole space, a unit-step increment
bound gives a scaled bound at every positive step, with inequalities in `EReal`. -/
lemma recessionFunction_ray_bound {n : Nat} {C : Set (Fin n → Real)}
    {f : (Fin n → Real) → Real} (hC : C = Set.univ)
    (hf : ProperConvexFunctionOn C (fun x => (f x : EReal))) :
    ∀ {y : Fin n → Real} {v : Real},
      (∀ x, ((f (x + y) - f x : Real) : EReal) ≤ (v : EReal)) →
      ∀ t > 0, ∀ x,
        ((f (x + t • y) - f x : Real) : EReal) ≤ ((t * v : Real) : EReal) := by
  intro y v hstep t ht x
  have hstep' : ∀ x, f (x + y) - f x ≤ v := by
    intro x
    have hx := hstep x
    exact (EReal.coe_le_coe_iff).1 (by simpa using hx)
  have hbound :
      f (x + t • y) - f x ≤ t * v :=
    recessionFunction_ray_bound_real (C := C) (f := f) hC hf hstep' t ht x
  exact (EReal.coe_le_coe_iff).2 (by simpa using hbound)

/-- A pointwise bound on `f0_plus` is equivalent to bounds on all ray difference quotients. -/
lemma recessionFunction_le_iff_ray {n : Nat} {C : Set (Fin n → Real)}
    {f : (Fin n → Real) → Real} {f0_plus : (Fin n → Real) → EReal}
    (hC : C = Set.univ)
    (hf : ProperConvexFunctionOn C (fun x => (f x : EReal)))
    (hf0_plus :
      ∀ y : Fin n → Real,
        f0_plus y = recessionIncrementSupOn C f y) :
    ∀ y : Fin n → Real, ∀ v : Real,
      f0_plus y ≤ (v : EReal) ↔
        ∀ x : Fin n → Real, ∀ t : Real, 0 < t →
          ((f (x + t • y) - f x) / t : Real) ≤ v := by
  intro y v
  constructor
  · intro hle x t ht
    have hstep :
        ∀ x, ((f (x + y) - f x : Real) : EReal) ≤ (v : EReal) := by
      intro x
      have hx : x ∈ C := by simp [hC]
      exact
        (recessionFunction_le_iff (C := C) (f := f) (f0_plus := f0_plus) hf0_plus y v).1 hle x
          hx
    have hbound :
        ((f (x + t • y) - f x : Real) : EReal) ≤ ((t * v : Real) : EReal) :=
      recessionFunction_ray_bound (C := C) (f := f) hC hf (y := y) (v := v) hstep t ht x
    have hbound_real : f (x + t • y) - f x ≤ t * v := by
      exact (EReal.coe_le_coe_iff).1 (by simpa using hbound)
    have hbound_real' : f (x + t • y) - f x ≤ v * t := by
      simpa [mul_comm] using hbound_real
    exact (div_le_iff₀ ht).2 hbound_real'
  · intro h
    have hstep :
        ∀ x ∈ C, ((f (x + y) - f x : Real) : EReal) ≤ (v : EReal) := by
      intro x hx
      have h' :
          ((f (x + (1 : Real) • y) - f x) / (1 : Real) : Real) ≤ v :=
        h x 1 (by exact zero_lt_one)
      have h'' : f (x + y) - f x ≤ v := by
        simpa using h'
      exact (EReal.coe_le_coe_iff).2 h''
    exact
      (recessionFunction_le_iff (C := C) (f := f) (f0_plus := f0_plus) hf0_plus y v).2 hstep

/-- Subadditivity of the recession formula when the domain is the whole space. -/
lemma recessionFunction_subadditive_univ {n : Nat} {C : Set (Fin n → Real)}
    {f : (Fin n → Real) → Real} {f0_plus : (Fin n → Real) → EReal}
    (hC : C = Set.univ)
    (hf0_plus :
      ∀ y : Fin n → Real,
        f0_plus y = recessionIncrementSupOn C f y) :
    ∀ y1 y2 : Fin n → Real, f0_plus (y1 + y2) ≤ f0_plus y1 + f0_plus y2 := by
  classical
  intro y1 y2
  have hle :
      sSup { r : EReal | ∃ x ∈ C, r = ((f (x + y1 + y2) - f x : Real) : EReal) } ≤
        f0_plus y1 + f0_plus y2 := by
    refine sSup_le ?_
    intro r hr
    rcases hr with ⟨x, hx, rfl⟩
    have hx' : x + y1 ∈ C := by
      simp [hC]
    have h1 :
        ((f (x + y1) - f x : Real) : EReal) ≤ f0_plus y1 := by
      have hmem :
          ((f (x + y1) - f x : Real) : EReal) ∈
            { r : EReal | ∃ x ∈ C, r = ((f (x + y1) - f x : Real) : EReal) } := by
        exact ⟨x, hx, rfl⟩
      have hle :=
        le_sSup hmem
      simpa [hf0_plus, recessionIncrementSupOn] using hle
    have h2 :
        ((f (x + y1 + y2) - f (x + y1) : Real) : EReal) ≤ f0_plus y2 := by
      have h2' :
          ((f ((x + y1) + y2) - f (x + y1) : Real) : EReal) ≤ f0_plus y2 := by
        have hmem :
            ((f ((x + y1) + y2) - f (x + y1) : Real) : EReal) ∈
              { r : EReal | ∃ x ∈ C, r = ((f (x + y2) - f x : Real) : EReal) } := by
          exact ⟨x + y1, hx', rfl⟩
        have hle := le_sSup hmem
        simpa [hf0_plus, recessionIncrementSupOn] using hle
      simpa [add_assoc] using h2'
    have hsum_real :
        f (x + y1 + y2) - f x =
          (f (x + y1) - f x) + (f (x + y1 + y2) - f (x + y1)) := by
      ring
    have hsum :
        ((f (x + y1 + y2) - f x : Real) : EReal) =
          ((f (x + y1) - f x : Real) : EReal) +
            ((f (x + y1 + y2) - f (x + y1) : Real) : EReal) := by
      rw [hsum_real, EReal.coe_add]
    calc
      ((f (x + y1 + y2) - f x : Real) : EReal)
          = ((f (x + y1) - f x : Real) : EReal) +
              ((f (x + y1 + y2) - f (x + y1) : Real) : EReal) := hsum
      _ ≤ f0_plus y1 + f0_plus y2 := add_le_add h1 h2
  simpa [hf0_plus, recessionIncrementSupOn, add_assoc] using hle

/-- Convexity of the recession function on `Set.univ` from subadditivity and pos. homogeneity. -/
lemma recessionFunction_convex_univ {n : Nat} {C : Set (Fin n → Real)}
    {f : (Fin n → Real) → Real} {f0_plus : (Fin n → Real) → EReal}
    (hC : C = Set.univ)
    (hf : ProperConvexFunctionOn C (fun x => (f x : EReal)))
    (hf0_plus :
      ∀ y : Fin n → Real,
        f0_plus y = recessionIncrementSupOn C f y)
    (hpos : PositivelyHomogeneous f0_plus) :
    ConvexFunctionOn (Set.univ : Set (Fin n → Real)) f0_plus := by
  have hsub :
      ∀ y1 y2 : Fin n → Real, f0_plus (y1 + y2) ≤ f0_plus y1 + f0_plus y2 :=
    recessionFunction_subadditive_univ (C := C) (f := f) (f0_plus := f0_plus) hC hf0_plus
  have hnotbot :
      ∀ y : Fin n → Real, f0_plus y ≠ (⊥ : EReal) :=
    recessionFunction_ne_bot (C := C) (f := f) (f0_plus := f0_plus) hf hf0_plus
  have hconv : ConvexFunction f0_plus :=
    convex_of_subadditive_posHom (hpos := hpos) hsub hnotbot
  simpa [ConvexFunction] using hconv

/-- Along a fixed ray, the difference quotient is monotone in the step length. -/
lemma differenceQuotient_monotone {n : Nat} {C : Set (Fin n → Real)}
    {f : (Fin n → Real) → Real} (hC : C = Set.univ)
    (hf : ProperConvexFunctionOn C (fun x => (f x : EReal))) :
    ∀ x y : Fin n → Real,
      Monotone (fun t : {t : ℝ // 0 < t} => (f (x + (t : ℝ) • y) - f x) / (t : ℝ)) := by
  classical
  intro x y s t hst
  let L : ℝ →ᵃ[ℝ] (Fin n → Real) := AffineMap.lineMap (k := ℝ) x (x + y)
  have hconv :
      ConvexOn ℝ (Set.univ : Set (Fin n → Real)) f :=
    convexOn_real_of_convexFunctionOn_ereal_univ (C := C) (f := f) hC hf
  have hconv_comp :
      ConvexOn ℝ (Set.univ : Set ℝ)
        (fun t => f (L t)) := by
    simpa [L] using! (hconv.comp_affineMap (AffineMap.lineMap (k := ℝ) x (x + y)))
  have hlineMap :
      ∀ t : ℝ, L t = x + t • y := by
    intro t
    simpa [L, vadd_eq_add, add_comm, add_left_comm, add_assoc] using
      (AffineMap.lineMap_vadd_apply (k := ℝ) (p := x) (v := y) (c := t))
  have hx0 : L 0 = x := by
    simp [L]
  have hsec :
      (f (L (s : ℝ)) - f (L 0)) /
          ((s : ℝ) - 0) ≤
        (f (L (t : ℝ)) - f (L 0)) /
          ((t : ℝ) - 0) :=
    hconv_comp.secant_mono (a := 0) (x := (s : ℝ)) (y := (t : ℝ)) (by simp) (by simp) (by simp)
      (ne_of_gt s.2) (ne_of_gt t.2) (by simpa using hst)
  simpa [hlineMap, hx0] using hsec

/-- On the whole space, the recession increment supremum equals the indexed
supremum of the increments over all base points. -/
lemma recessionFunction_iSup_formula {n : Nat} {C : Set (Fin n → Real)}
    {f : (Fin n → Real) → Real} {f0_plus : (Fin n → Real) → EReal}
    (hC : C = Set.univ)
    (hf0_plus :
      ∀ y : Fin n → Real,
        f0_plus y = recessionIncrementSupOn C f y) :
    ∀ y : Fin n → Real,
      f0_plus y =
        ⨆ x : Fin n → Real, ((f (x + y) - f x : Real) : EReal) := by
  intro y
  have hset :
      { r : EReal | ∃ x ∈ C, r = ((f (x + y) - f x : Real) : EReal) } =
        Set.range (fun x : Fin n → Real => ((f (x + y) - f x : Real) : EReal)) := by
    ext r
    constructor
    · intro hr
      rcases hr with ⟨x, hx, rfl⟩
      exact ⟨x, rfl⟩
    · intro hr
      rcases hr with ⟨x, rfl⟩
      exact ⟨x, by simp [hC], rfl⟩
  calc
    f0_plus y =
        sSup { r : EReal | ∃ x ∈ C, r = ((f (x + y) - f x : Real) : EReal) } := hf0_plus _
    _ = sSup (Set.range (fun x : Fin n → Real => ((f (x + y) - f x : Real) : EReal))) := by
        rw [hset]
    _ = ⨆ x : Fin n → Real, ((f (x + y) - f x : Real) : EReal) := by
        simp [sSup_range]

/-- Closedness of `f` implies lower semicontinuity of the recession function. -/
lemma recessionFunction_lsc_of_closed {n : Nat} {C : Set (Fin n → Real)}
    {f : (Fin n → Real) → Real} {f0_plus : (Fin n → Real) → EReal}
    (hC : C = Set.univ)
    (hf0_plus :
      ∀ y : Fin n → Real,
        f0_plus y = recessionIncrementSupOn C f y)
    (hclosed : ERealFunction.ClosedConvexFunction (fun x => (f x : EReal))) :
    LowerSemicontinuous f0_plus := by
  have hf0_plus_iSup :=
    recessionFunction_iSup_formula (C := C) (f := f) (f0_plus := f0_plus) hC hf0_plus
  have hls_f : LowerSemicontinuous (fun x => (f x : EReal)) := hclosed.2
  have hclosed_sub :
      ∀ α : Real, IsClosed {x : Fin n → Real | (f x : EReal) ≤ (α : EReal)} :=
    (lowerSemicontinuous_iff_isClosed_real_sublevelSets (fun x => (f x : EReal))).1 hls_f
  have hls_diff :
      ∀ x : Fin n → Real,
        LowerSemicontinuous (fun y : Fin n → Real => ((f (x + y) - f x : Real) : EReal)) := by
    intro x
    refine
      (lowerSemicontinuous_iff_isClosed_real_sublevelSets
        (fun y => ((f (x + y) - f x : Real) : EReal))).2 ?_
    intro α
    have hset :
        {y : Fin n → Real | ((f (x + y) - f x : Real) : EReal) ≤ (α : EReal)} =
          {y : Fin n → Real | (f (x + y) : EReal) ≤ ((α + f x : Real) : EReal)} := by
      ext y
      constructor
      · intro hy
        have hy' : f (x + y) - f x ≤ α :=
          (EReal.coe_le_coe_iff).1 (by simpa using hy)
        have : f (x + y) ≤ α + f x := by linarith
        exact (EReal.coe_le_coe_iff).2 this
      · intro hy
        have hy' : f (x + y) ≤ α + f x :=
          (EReal.coe_le_coe_iff).1 (by simpa using hy)
        have : f (x + y) - f x ≤ α := by linarith
        exact (EReal.coe_le_coe_iff).2 this
    have hcont : Continuous (fun y : Fin n → Real => x + y) := by
      simpa using! (continuous_const.add continuous_id)
    have hclosed_pre :
        IsClosed {y : Fin n → Real | (f (x + y) : EReal) ≤ ((α + f x : Real) : EReal)} := by
      have hclosed_sub' :
          IsClosed {z : Fin n → Real | (f z : EReal) ≤ ((α + f x : Real) : EReal)} :=
        hclosed_sub (α + f x)
      simpa [Set.preimage] using hclosed_sub'.preimage hcont
    change IsClosed {y : Fin n → Real | ((f (x + y) - f x : Real) : EReal) ≤ (α : EReal)}
    rwa [hset]
  have hls :
      LowerSemicontinuous
        (fun y : Fin n → Real =>
          ⨆ x : Fin n → Real, ((f (x + y) - f x : Real) : EReal)) :=
    lowerSemicontinuous_iSup hls_diff
  have hf0_plus_eq :
      f0_plus = fun y : Fin n → Real => ⨆ x : Fin n → Real, ((f (x + y) - f x : Real) : EReal) := by
    funext y
    exact hf0_plus_iSup y
  rwa [hf0_plus_eq]

/-- A ray bound at one base point extends to all base points for closed convex `f`. -/
lemma ray_bound_extend_closed {n : Nat} {f : (Fin n → Real) → Real}
    {x0 y : Fin n → Real} {v : Real}
    (hclosed : ERealFunction.ClosedConvexFunction (fun x => (f x : EReal)))
    (hbound : ∀ t > 0, ((f (x0 + t • y) - f x0) / t : Real) ≤ v) :
    ∀ x : Fin n → Real, ∀ t : Real, 0 < t →
      ((f (x + t • y) - f x) / t : Real) ≤ v := by
  let P := epigraph (Set.univ : Set (Fin n → Real)) (fun x => (f x : EReal))
  have hbase (x : Fin n → Real) : (x, f x) ∈ P :=
    mem_epigraph_univ_iff.mpr le_rfl
  have hclosedP : IsClosed P := by
    dsimp [P]
    rw [epigraph_univ_eq_realEpigraph]
    exact hclosed.2.isClosed_real_epigraph
  have hconvP : Convex ℝ P :=
    convex_epigraph_of_convexFunctionOn hclosed.1
  have hray (t : ℝ) (ht : 0 ≤ t) : (x0, f x0) + t • (y, v) ∈ P := by
    rcases ht.eq_or_lt with rfl | ht
    · simpa using hbase x0
    have h := (div_le_iff₀ ht).mp (hbound t ht)
    have hle : f (x0 + t • y) ≤ f x0 + t * v := by
      rw [mul_comm t v]
      linarith
    exact mem_epigraph_univ_iff.mpr (EReal.coe_le_coe_iff.mpr hle)
  have hdir := halfline_mem_recessionCone ⟨(x0, f x0), hbase x0⟩ hclosedP hconvP hray
  intro x t ht
  have hmem := Set.mem_rayRecessionCone_iff.mp hdir (hbase x) t ht.le
  have hle : f (x + t • y) ≤ f x + t * v :=
    EReal.coe_le_coe_iff.mp (mem_epigraph_univ_iff.mp hmem)
  apply (div_le_iff₀ ht).mpr
  rw [mul_comm v t]
  linarith

/-- For a proper closed convex real function on the whole space with a positively
homogeneous recession increment supremum, the supremum of the positive-step
ray quotients at any base point equals the recession value in that direction. -/
lemma ray_sSup_eq_of_closed {n : Nat} {C : Set (Fin n → Real)}
    {f : (Fin n → Real) → Real} {f0_plus : (Fin n → Real) → EReal}
    (hC : C = Set.univ)
    (hf : ProperConvexFunctionOn C (fun x => (f x : EReal)))
    (hf0_plus :
      ∀ y : Fin n → Real,
        f0_plus y = recessionIncrementSupOn C f y)
    (hpos : PositivelyHomogeneous f0_plus)
    (hclosed : ERealFunction.ClosedConvexFunction (fun x => (f x : EReal))) :
    ∀ x y : Fin n → Real,
      f0_plus y =
        sSup { r : EReal |
          ∃ t : Real, 0 < t ∧ r = (((f (x + t • y) - f x) / t : Real) : EReal) } := by
  classical
  intro x y
  set S : Set EReal :=
      { r : EReal |
        ∃ t : Real, 0 < t ∧ r = (((f (x + t • y) - f x) / t : Real) : EReal) } with hS
  have hiff :
      ∀ v : Real, f0_plus y ≤ (v : EReal) ↔
        ∀ t > 0, ((f (x + t • y) - f x) / t : Real) ≤ v := by
    intro v
    constructor
    · intro hle t ht
      have hle' :=
        (recessionFunction_le_iff_ray (C := C) (f := f) (f0_plus := f0_plus) hC hf hf0_plus y v).1
          hle
      exact hle' x t ht
    · intro hbound
      have hbound' :
          ∀ x' : Fin n → Real, ∀ t : Real, 0 < t →
            ((f (x' + t • y) - f x') / t : Real) ≤ v := by
        intro x' t ht
        exact ray_bound_extend_closed (f := f) (x0 := x) (y := y) (v := v) hclosed hbound x' t ht
      exact
        (recessionFunction_le_iff_ray (C := C) (f := f) (f0_plus := f0_plus) hC hf hf0_plus y v).2
          hbound'
  have hle_sup : f0_plus y ≤ sSup S := by
    refine (le_sSup_iff).2 ?_
    intro b hb
    rcases (EReal.exists (p := fun r => r = b)).1 ⟨b, rfl⟩ with hb_bot | hb_top | hb_real
    · have hS_nonempty : S.Nonempty := by
        refine ⟨(((f (x + (1 : Real) • y) - f x) / (1 : Real) : Real) : EReal), ?_⟩
        exact ⟨1, by exact zero_lt_one, by simp⟩
      rcases hS_nonempty with ⟨r, hr⟩
      have hbot : r ≤ (⊥ : EReal) := by
        simpa [hb_bot.symm] using hb hr
      have hbot' : r = (⊥ : EReal) := (le_bot_iff).1 hbot
      rcases hr with ⟨t, ht, rfl⟩
      simp at hbot'
    · have hb_top' : b = (⊤ : EReal) := hb_top.symm
      simp [hb_top']
    · rcases hb_real with ⟨v, rfl⟩
      have hbound : ∀ t > 0, ((f (x + t • y) - f x) / t : Real) ≤ v := by
        intro t ht
        have hr : (((f (x + t • y) - f x) / t : Real) : EReal) ∈ S :=
          ⟨t, ht, rfl⟩
        have hr_le : (((f (x + t • y) - f x) / t : Real) : EReal) ≤ (v : EReal) := hb hr
        exact (EReal.coe_le_coe_iff).1 (by simpa using hr_le)
      exact (hiff v).2 hbound
  have hsup_le : sSup S ≤ f0_plus y := by
    refine (sSup_le_iff).2 ?_
    intro r hr
    rcases hr with ⟨t, ht, rfl⟩
    rcases (EReal.exists (p := fun r => r = f0_plus y)).1 ⟨f0_plus y, rfl⟩ with hbot | htop | hreal
    · have hne :
        f0_plus y ≠ (⊥ : EReal) :=
        recessionFunction_ne_bot (C := C) (f := f) (f0_plus := f0_plus) hf hf0_plus y
      exact (hne hbot.symm).elim
    · have htop' : f0_plus y = (⊤ : EReal) := htop.symm
      simp [htop']
    · rcases hreal with ⟨w, hw⟩
      have hx : x ∈ C := by simp [hC]
      have hle_sSup :
          ((f (x + t • y) - f x : Real) : EReal) ≤ f0_plus (t • y) := by
        have hmem :
            ((f (x + t • y) - f x : Real) : EReal) ∈
              { r : EReal | ∃ x ∈ C, r = ((f (x + t • y) - f x : Real) : EReal) } := by
          exact ⟨x, hx, rfl⟩
        have hsup := le_sSup hmem
        simpa [hf0_plus, recessionIncrementSupOn] using hsup
      have hpos' : f0_plus (t • y) = (t : EReal) * f0_plus y := by
        simpa only [EReal.real_smul_def] using hpos.map_smul_of_pos ht y
      have hle' :
          ((f (x + t • y) - f x : Real) : EReal) ≤ (t : EReal) * (w : EReal) := by
        simpa [hpos', hw] using hle_sSup
      have hle_real :
          f (x + t • y) - f x ≤ t * w := by
        have hle'' :
            ((f (x + t • y) - f x : Real) : EReal) ≤ ((t * w : Real) : EReal) := by
          simpa [EReal.coe_mul, hw] using hle'
        exact (EReal.coe_le_coe_iff).1 hle''
      have hle_div : ((f (x + t • y) - f x) / t : Real) ≤ w := by
        exact (div_le_iff₀ ht).2 (by simpa [mul_comm] using hle_real)
      have hle_ereal :
          (((f (x + t • y) - f x) / t : Real) : EReal) ≤ (w : EReal) :=
        (EReal.coe_le_coe_iff).2 hle_div
      simpa [hw] using hle_ereal
  exact le_antisymm hle_sup hsup_le

/-- For a proper closed convex real function on the whole space with a positively
homogeneous recession increment supremum, the ray quotients at any base point
converge in `EReal` to the recession value as the real step tends to infinity. -/
lemma ray_limit_monotone {n : Nat} {C : Set (Fin n → Real)}
    {f : (Fin n → Real) → Real} {f0_plus : (Fin n → Real) → EReal}
    (hC : C = Set.univ)
    (hf : ProperConvexFunctionOn C (fun x => (f x : EReal)))
    (hf0_plus :
      ∀ y : Fin n → Real,
        f0_plus y = recessionIncrementSupOn C f y)
    (hpos : PositivelyHomogeneous f0_plus)
    (hclosed : ERealFunction.ClosedConvexFunction (fun x => (f x : EReal))) :
    ∀ x y : Fin n → Real,
      Filter.Tendsto
        (fun t : Real => (((f (x + t • y) - f x) / t : Real) : EReal))
        Filter.atTop (𝓝 (f0_plus y)) := by
  classical
  intro x y
  let fquot : ℝ → EReal :=
    fun t => (((f (x + t • y) - f x) / t : Real) : EReal)
  let q : {t : ℝ // 0 < t} → EReal :=
    fun t => fquot (t : ℝ)
  have hmono : Monotone q := by
    intro s t hst
    have hst' :=
      (differenceQuotient_monotone (C := C) (f := f) hC hf x y) hst
    exact (EReal.coe_le_coe_iff).2 (by simpa using hst')
  have htend_sub : Filter.Tendsto q Filter.atTop (𝓝 (⨆ t, q t)) :=
    tendsto_atTop_iSup hmono
  have hset :
      { r : EReal |
        ∃ t : Real, 0 < t ∧ r = (((f (x + t • y) - f x) / t : Real) : EReal) } =
        Set.range q := by
    ext r
    constructor
    · intro hr
      rcases hr with ⟨t, ht, rfl⟩
      refine ⟨⟨t, ht⟩, ?_⟩
      simp [q, fquot]
    · intro hr
      rcases hr with ⟨t, rfl⟩
      exact ⟨t, t.2, by simp [q, fquot]⟩
  have hsup_eq :
      f0_plus y = (⨆ t, q t) := by
    have hsup :=
      ray_sSup_eq_of_closed (C := C) (f := f) (f0_plus := f0_plus) hC hf hf0_plus hpos hclosed x y
    have hsup' :
        sSup { r : EReal |
          ∃ t : Real, 0 < t ∧ r = (((f (x + t • y) - f x) / t : Real) : EReal) } =
          (⨆ t, q t) := by
      calc
        sSup { r : EReal |
            ∃ t : Real, 0 < t ∧ r = (((f (x + t • y) - f x) / t : Real) : EReal) }
            = sSup (Set.range q) := by simp [hset]
        _ = ⨆ t, q t := by
            simp [sSup_range]
    exact hsup.trans hsup'
  have htend_sub' : Filter.Tendsto q Filter.atTop (𝓝 (f0_plus y)) := by
    simpa [hsup_eq] using htend_sub
  exact (Filter.tendsto_comp_val_Ioi_atTop (a := (0 : ℝ))).mp htend_sub'

/-- Let `f` be real-valued and proper convex on the whole coordinate space `C`.
If `f0_plus` is given by the supremum of the unit-step increments `f (x + y) - f x`
over `x ∈ C`, then it is positively homogeneous and proper convex. If `f` is closed
convex, then `f0_plus` is closed convex, and at each base point `x ∈ C` its value in
direction `y` equals both the supremum of the positive-step ray quotients and their
limit as the real step tends to infinity. -/
theorem ERealFunction.recessionIncrementSupOn_properties {n : Nat}
    {C : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ}
    {f0_plus : (Fin n → ℝ) → EReal}
    (hf : ProperConvexFunctionOn C (fun x => (f x : EReal)))
    (hC : C = Set.univ)
    (hf0_plus :
      ∀ y : Fin n → ℝ,
        f0_plus y = recessionIncrementSupOn C f y) :
    PositivelyHomogeneous f0_plus ∧
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f0_plus ∧
      (∀ y : Fin n → ℝ,
        f0_plus y = recessionIncrementSupOn C f y) ∧
      (ERealFunction.ClosedConvexFunction (fun x => (f x : EReal)) →
        ERealFunction.ClosedConvexFunction f0_plus ∧
          ∀ x ∈ C, ∀ y : Fin n → ℝ,
            f0_plus y =
              sSup { r : EReal |
                ∃ t : ℝ, 0 < t ∧ r = (((f (x + t • y) - f x) / t : ℝ) : EReal) } ∧
            Filter.Tendsto
              (fun t : ℝ => (((f (x + t • y) - f x) / t : ℝ) : EReal))
              Filter.atTop (𝓝 (f0_plus y))) := by
  classical
  have hpos : PositivelyHomogeneous f0_plus := by
    have hcone :
        ∀ t : ℝ, 0 < t →
          Set.image (fun p : (Fin n → ℝ) × ℝ => t • p) (epigraph (Set.univ) f0_plus) ⊆
            epigraph (Set.univ) f0_plus := by
      intro t ht p hp
      rcases hp with ⟨⟨y, μ⟩, hmem, rfl⟩
      have hle : f0_plus y ≤ (μ : EReal) := (mem_epigraph_univ_iff).1 hmem
      have hstep :
          ∀ x ∈ C, ((f (x + y) - f x : ℝ) : EReal) ≤ (μ : EReal) :=
        (recessionFunction_le_iff (C := C) (f := f) (f0_plus := f0_plus) hf0_plus y μ).1 hle
      have hstep' : ∀ x, ((f (x + y) - f x : ℝ) : EReal) ≤ (μ : EReal) := by
        intro x
        have hx := hstep x (by simp [hC])
        simpa using hx
      have hbound :
          ∀ x, ((f (x + t • y) - f x : ℝ) : EReal) ≤ ((t * μ : ℝ) : EReal) := by
        intro x
        exact recessionFunction_ray_bound (hC := hC) (hf := hf) (y := y) (v := μ) hstep' t ht x
      have hboundC :
          ∀ x ∈ C, ((f (x + t • y) - f x : ℝ) : EReal) ≤ ((t * μ : ℝ) : EReal) := by
        intro x hx
        simpa using hbound x
      have hle' : f0_plus (t • y) ≤ ((t * μ : ℝ) : EReal) :=
        (recessionFunction_le_iff (C := C) (f := f) (f0_plus := f0_plus) hf0_plus (t • y)
            (t * μ)).2 hboundC
      exact (mem_epigraph_univ_iff).2 hle'
    exact posHom_of_epigraph_cone (f := f0_plus) hcone
  have hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f0_plus := by
    -- Proper convexity should follow from convexity of `f` and the recession formula.
    have hnotbot :
        ∀ y : Fin n → ℝ, f0_plus y ≠ (⊥ : EReal) :=
      recessionFunction_ne_bot (C := C) (f := f) (f0_plus := f0_plus) hf hf0_plus
    have hne_epi :
        Set.Nonempty (epigraph (Set.univ : Set (Fin n → ℝ)) f0_plus) :=
      recessionFunction_epigraph_nonempty (C := C) (f := f) (f0_plus := f0_plus) hf hf0_plus
    have hconv : ConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f0_plus := by
      exact
        recessionFunction_convex_univ (C := C) (f := f) (f0_plus := f0_plus) hC hf hf0_plus hpos
    refine ⟨hconv, hne_epi, ?_⟩
    intro x hx
    exact hnotbot x
  refine ⟨hpos, hproper, ?_, ?_⟩
  · exact hf0_plus
  · -- Closedness and the ray formula require additional properties of the difference quotients.
    intro hclosed
    have hclosed_f0 :
        ERealFunction.ClosedConvexFunction f0_plus := by
      have hls_f0 :
          LowerSemicontinuous f0_plus :=
        recessionFunction_lsc_of_closed (C := C) (f := f) (f0_plus := f0_plus) hC hf0_plus
          hclosed
      exact (properConvexFunction_closed_iff_lowerSemicontinuous (f := f0_plus) hproper).2 hls_f0
    refine ⟨hclosed_f0, ?_⟩
    intro x hx y
    refine ⟨?_, ?_⟩
    · simpa using
        (ray_sSup_eq_of_closed (C := C) (f := f) (f0_plus := f0_plus)
          hC hf hf0_plus hpos hclosed x y)
    · simpa using
        (ray_limit_monotone (C := C) (f := f) (f0_plus := f0_plus)
          hC hf hf0_plus hpos hclosed x y)

/-- Each recession difference is bounded above by `f0_plus`. -/
lemma recessionFunction_diff_le_sup {n : Nat}
    {f : (Fin n → Real) → Real} {f0_plus : (Fin n → Real) → EReal}
    (hf0_plus : ∀ y : Fin n → Real, f0_plus y = recessionIncrementSupOn Set.univ f y) :
    ∀ x y : Fin n → Real, ((f (x + y) - f x : Real) : EReal) ≤ f0_plus y := by
  intro x y
  rw [hf0_plus y, recessionIncrementSupOn]
  exact le_sSup ⟨x, Set.mem_univ x, rfl⟩

/-- The recession function controls increments of `f`. -/
lemma recessionFunction_additive_majorant {n : Nat}
    {f : (Fin n → Real) → Real} {f0_plus : (Fin n → Real) → EReal}
    (hf0_plus : ∀ y : Fin n → Real, f0_plus y = recessionIncrementSupOn Set.univ f y) :
    ∀ x y : Fin n → Real, (f (x + y) : EReal) ≤ (f x : EReal) + f0_plus y := by
  intro x y
  have hdiff :
      ((f (x + y) - f x : Real) : EReal) ≤ f0_plus y :=
    recessionFunction_diff_le_sup (f := f) (f0_plus := f0_plus) hf0_plus x y
  have hsum_le :
      (f x : EReal) + ((f (x + y) - f x : Real) : EReal) ≤ (f x : EReal) + f0_plus y := by
    exact add_le_add_right hdiff (f x : EReal)
  have hsum :
      (f x : EReal) + ((f (x + y) - f x : Real) : EReal) = (f (x + y) : EReal) := by
    have hsum' : f x + (f (x + y) - f x) = f (x + y) := by
      linarith
    calc
      (f x : EReal) + ((f (x + y) - f x : Real) : EReal) =
          ((f x + (f (x + y) - f x) : Real) : EReal) := by
            simpa using (EReal.coe_add (f x) (f (x + y) - f x)).symm
      _ = (f (x + y) : EReal) := by
          simp [hsum']
  calc
    (f (x + y) : EReal) =
        (f x : EReal) + ((f (x + y) - f x : Real) : EReal) := by
          symm
          exact hsum
    _ ≤ (f x : EReal) + f0_plus y := hsum_le

/-- Any additive majorant bounds the recession function pointwise. -/
lemma recessionFunction_le_of_additive_majorant {n : Nat}
    {f : (Fin n → Real) → Real} {f0_plus : (Fin n → Real) → EReal}
    (hf0_plus : ∀ y : Fin n → Real, f0_plus y = recessionIncrementSupOn Set.univ f y)
    (hne : ∀ x : Fin n → Real, (f x : EReal) ≠ (⊥ : EReal)) :
    ∀ h : (Fin n → Real) → EReal,
      (∀ z x : Fin n → Real, (f z : EReal) ≤ (f x : EReal) + h (z - x)) →
        f0_plus ≤ h := by
  classical
  intro h hmajor y
  have hf0_plus_eq :
      f0_plus y =
        ⨆ x : Fin n → Real, ((f (x + y) - f x : Real) : EReal) :=
    recessionFunction_iSup_formula (C := Set.univ) (f := f) (f0_plus := f0_plus) rfl hf0_plus y
  have hsup :
      (⨆ x : Fin n → Real, ((f (x + y) - f x : Real) : EReal)) ≤ h y := by
    refine iSup_le ?_
    intro x
    have hxy : (f (x + y) : EReal) ≤ (f x : EReal) + h y := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hmajor (x + y) x
    rcases (EReal.exists (p := fun r => r = h y)).1 ⟨h y, rfl⟩ with hy_bot | hy_top | hy_real
    · have hy_bot' : h y = (⊥ : EReal) := hy_bot.symm
      have hxy' : (f (x + y) : EReal) ≤ (⊥ : EReal) := by
        have hxy'' := hxy
        simp [hy_bot'] at hxy''
      have hbot : (f (x + y) : EReal) = (⊥ : EReal) := (le_bot_iff).1 hxy'
      exact (hne (x + y) hbot).elim
    · have hy_top' : h y = (⊤ : EReal) := hy_top.symm
      simp [hy_top']
    · rcases hy_real with ⟨v, hv⟩
      have hxy' : (f (x + y) : EReal) ≤ (f x : EReal) + (v : EReal) := by
        simpa [hv] using hxy
      have hxy_real : f (x + y) ≤ f x + v := by
        have hxy'' : (f (x + y) : EReal) ≤ ((f x + v : Real) : EReal) := by
          simpa [EReal.coe_add] using hxy'
        exact (EReal.coe_le_coe_iff).1 hxy''
      have hdiff_real : f (x + y) - f x ≤ v := by
        linarith
      have hdiff : ((f (x + y) - f x : Real) : EReal) ≤ (v : EReal) :=
        (EReal.coe_le_coe_iff).2 hdiff_real
      simpa [hv] using hdiff
  simpa [hf0_plus_eq] using hsup

/-- For a real-valued proper convex function f, its recession increment supremum is the
least extended-real function h satisfying f z ≤ f x + h (z - x) for all z and x. -/
theorem recessionFunction_least_additive_majorant {n : Nat}
    {f : (Fin n → Real) → Real} {f0_plus : (Fin n → Real) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (fun x => (f x : EReal)))
    (hf0_plus : ∀ y : Fin n → Real, f0_plus y = recessionIncrementSupOn Set.univ f y) :
    (∀ z x : Fin n → Real, (f z : EReal) ≤ (f x : EReal) + f0_plus (z - x)) ∧
      (∀ h : (Fin n → Real) → EReal,
        (∀ z x : Fin n → Real, (f z : EReal) ≤ (f x : EReal) + h (z - x)) →
          f0_plus ≤ h) := by
  refine ⟨?_, ?_⟩
  · intro z x
    have hxy :
        (f (x + (z - x)) : EReal) ≤ (f x : EReal) + f0_plus (z - x) :=
      recessionFunction_additive_majorant (f := f) (f0_plus := f0_plus) hf0_plus x (z - x)
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hxy
  · intro h hmajor
    have hne : ∀ x : Fin n → Real, (f x : EReal) ≠ (⊥ : EReal) := by
      intro x
      exact hf.2.2 x (by simp)
    exact
      recessionFunction_le_of_additive_majorant (f := f) (f0_plus := f0_plus) hf0_plus hne h
        hmajor

/-- A ray difference-quotient limit yields the inverse right scalar multiple limit. -/
lemma tendsto_rightScalarMultiple_inv_of_ray_limit {n : Nat}
    {f : (Fin n → Real) → Real} {f0_plus : (Fin n → Real) → EReal} {y : Fin n → Real}
    (hfconv : ConvexFunction (fun x => (f x : EReal)))
    (hlim :
      Filter.Tendsto
        (fun t : Real => (((f (t • y) - f 0) / t : Real) : EReal))
        Filter.atTop (𝓝 (f0_plus y))) :
    Filter.Tendsto
      (fun t : Real => rightScalarMultiple (fun x => (f x : EReal)) (t⁻¹) y)
      Filter.atTop (𝓝 (f0_plus y)) := by
  have hpos : ∀ᶠ t : ℝ in Filter.atTop, 0 < t := by
    refine (Filter.eventually_atTop.2 ?_)
    refine ⟨1, ?_⟩
    intro t ht
    linarith
  have hrewrite :
      (fun t : Real => rightScalarMultiple (fun x => (f x : EReal)) (t⁻¹) y) =ᶠ[Filter.atTop]
        fun t => ((t⁻¹ : Real) : EReal) * (f (t • y) : EReal) := by
    refine hpos.mono ?_
    intro t ht
    have ht' : 0 < (t⁻¹ : Real) := inv_pos.mpr ht
    simpa using
      (rightScalarMultiple_pos (f := fun x => (f x : EReal)) hfconv ht' y)
  have hconst_real :
      Filter.Tendsto (fun t : Real => f 0 / t) Filter.atTop (𝓝 (0 : Real)) := by
    have hmul :
        Filter.Tendsto (fun t : Real => (f 0) * t⁻¹) Filter.atTop (𝓝 ((f 0) * 0)) :=
      (tendsto_inv_atTop_zero.const_mul (f 0))
    simpa [div_eq_mul_inv] using hmul
  have hconst :
      Filter.Tendsto (fun t : Real => ((f 0 / t : Real) : EReal)) Filter.atTop (𝓝 (0 : EReal)) := by
    simpa using (EReal.tendsto_coe.2 hconst_real)
  have hsum :
      Filter.Tendsto
        (fun t : Real =>
          (((f (t • y) - f 0) / t : Real) : EReal) + ((f 0 / t : Real) : EReal))
        Filter.atTop (𝓝 (f0_plus y)) := by
    have hpair :
        Filter.Tendsto
          (fun t : Real =>
            ( (((f (t • y) - f 0) / t : Real) : EReal), ((f 0 / t : Real) : EReal) ))
          Filter.atTop (𝓝 (f0_plus y, (0 : EReal))) :=
      hlim.prodMk_nhds hconst
    have hadd :
        Filter.Tendsto (fun p : EReal × EReal => p.1 + p.2)
          (𝓝 (f0_plus y, (0 : EReal))) (𝓝 (f0_plus y + (0 : EReal))) :=
      (EReal.continuousAt_add (p := (f0_plus y, (0 : EReal))) (Or.inr (by simp))
        (Or.inr (by simp))).tendsto
    have hsum' := hadd.comp hpair
    simpa using! hsum'
  have hrewrite2 :
      (fun t : Real => ((t⁻¹ : Real) : EReal) * (f (t • y) : EReal)) =ᶠ[Filter.atTop]
        fun t =>
          (((f (t • y) - f 0) / t : Real) : EReal) + ((f 0 / t : Real) : EReal) := by
    refine (Filter.eventually_atTop.2 ?_)
    refine ⟨0, ?_⟩
    intro t _
    have hreal :
        t⁻¹ * f (t • y) =
          ((f (t • y) - f 0) / t) + (f 0 / t) := by
      calc
        t⁻¹ * f (t • y) = (f (t • y)) * t⁻¹ := by ring
        _ = (f (t • y) - f 0 + f 0) * t⁻¹ := by ring
        _ = (f (t • y) - f 0) * t⁻¹ + f 0 * t⁻¹ := by ring
        _ = ((f (t • y) - f 0) / t) + (f 0 / t) := by
              simp [div_eq_mul_inv, mul_comm]
    have hreal' :
        ((t⁻¹ * f (t • y) : Real) : EReal) =
          (((f (t • y) - f 0) / t + f 0 / t : Real) : EReal) :=
      congrArg (fun r : Real => (r : EReal)) hreal
    calc
      ((t⁻¹ : Real) : EReal) * (f (t • y) : EReal)
          = ((t⁻¹ * f (t • y) : Real) : EReal) := by
              simp [EReal.coe_mul]
      _ = (((f (t • y) - f 0) / t + f 0 / t : Real) : EReal) := hreal'
      _ =
          (((f (t • y) - f 0) / t : Real) : EReal) + ((f 0 / t : Real) : EReal) := by
            simp [EReal.coe_add]
  have hsum' :
      Filter.Tendsto
        (fun t : Real => ((t⁻¹ : Real) : EReal) * (f (t • y) : EReal))
        Filter.atTop (𝓝 (f0_plus y)) :=
    Filter.Tendsto.congr' hrewrite2.symm hsum
  exact Filter.Tendsto.congr' hrewrite.symm hsum'

/-- For a closed proper convex real-valued function, the right scalar multiple converges to
the recession value as the scale tends to zero through positive reals. The limit holds for each
direction in the effective domain and for all directions if zero belongs to the effective domain. -/
theorem recessionFunction_limit_rightScalarMultiple {n : Nat}
    {f : (Fin n → Real) → Real} {f0_plus : (Fin n → Real) → EReal}
    (hfclosed : ERealFunction.ClosedConvexFunction (fun x => (f x : EReal)))
    (hfproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (fun x => (f x : EReal)))
    (hf0_plus : ∀ y : Fin n → Real, f0_plus y = recessionIncrementSupOn Set.univ f y) :
    (∀ y ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) (fun x => (f x : EReal)),
        Filter.Tendsto
          (fun t : ℝ => rightScalarMultiple (fun x => (f x : EReal)) t y)
          (𝓝[>] (0 : ℝ)) (𝓝 (f0_plus y))) ∧
      ((0 : Fin n → Real) ∈
          effectiveDomain (Set.univ : Set (Fin n → Real)) (fun x => (f x : EReal)) →
        ∀ y : Fin n → Real,
          Filter.Tendsto
            (fun t : ℝ => rightScalarMultiple (fun x => (f x : EReal)) t y)
            (𝓝[>] (0 : ℝ)) (𝓝 (f0_plus y))) := by
  have hprop :=
    ERealFunction.recessionIncrementSupOn_properties (C := Set.univ) (f := f) (f0_plus := f0_plus)
      hfproper rfl hf0_plus
  have hconv : ConvexFunction (fun x => (f x : EReal)) := by
    simpa [ConvexFunction] using hfproper.1
  have hlim_ray :
      ∀ y : Fin n → Real,
        Filter.Tendsto
          (fun t : Real => (((f (t • y) - f 0) / t : Real) : EReal))
          Filter.atTop (𝓝 (f0_plus y)) := by
    have hclosed := hprop.2.2.2 hfclosed
    intro y
    simpa using (hclosed.2 0 (by simp) y).2
  have hlim_inv :
      ∀ y : Fin n → Real,
        Filter.Tendsto
          (fun t : Real => rightScalarMultiple (fun x => (f x : EReal)) (t⁻¹) y)
          Filter.atTop (𝓝 (f0_plus y)) := by
    intro y
    exact
      tendsto_rightScalarMultiple_inv_of_ray_limit (f := f) (f0_plus := f0_plus) (y := y) hconv
        (hlim_ray y)
  exact ⟨fun y _ =>
      (Real.tendsto_nhdsGT_zero_iff_comp_inv
        (fun t => rightScalarMultiple (fun x => (f x : EReal)) t y)).2 (hlim_inv y),
    fun _ y =>
      (Real.tendsto_nhdsGT_zero_iff_comp_inv
        (fun t => rightScalarMultiple (fun x => (f x : EReal)) t y)).2 (hlim_inv y)⟩

/-- For a proper convex real-valued function, a liminf below ⊤ at positive infinity
forces antitonicity along the entire affine parameter line through the given base point. -/
lemma ray_antitone_of_liminf_lt_top_real {n : Nat} {f : (Fin n → Real) → Real}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (fun x => (f x : EReal)))
    {x y : Fin n → Real} :
    Filter.liminf (fun t : ℝ => (f (x + t • y) : EReal)) Filter.atTop < (⊤ : EReal) →
      Antitone (fun t : ℝ => f (x + t • y)) := by
  classical
  intro hlim s t hst
  by_cases hst_eq : s = t
  · subst hst_eq
    exact le_rfl
  · have hst_lt : s < t := lt_of_le_of_ne hst hst_eq
    by_contra hle
    have hlt : f (x + s • y) < f (x + t • y) := lt_of_not_ge hle
    let v : ℝ := (f (x + t • y) - f (x + s • y)) / (t - s)
    have hvpos : 0 < v := by
      have hnum : 0 < f (x + t • y) - f (x + s • y) := sub_pos.mpr hlt
      have hden : 0 < t - s := sub_pos.mpr hst_lt
      exact div_pos hnum hden
    have hbound :
        ∀ M : ℝ, ∀ᶠ u : ℝ in Filter.atTop, (M : EReal) ≤ (f (x + u • y) : EReal) := by
      intro M
      refine (Filter.eventually_atTop).2 ?_
      refine ⟨max t (s + (M - f (x + s • y)) / v), ?_⟩
      intro u hu
      have hu_t : t ≤ u := le_of_max_le_left hu
      have hu_s : s + (M - f (x + s • y)) / v ≤ u := le_of_max_le_right hu
      have hus_pos : 0 < u - s := sub_pos.mpr (lt_of_lt_of_le hst_lt hu_t)
      have hmono :=
        differenceQuotient_monotone (C := Set.univ) (f := f) (hC := rfl) hf
          (x := x + s • y) (y := y)
      have hquot :
          (f (x + t • y) - f (x + s • y)) / (t - s) ≤
            (f (x + u • y) - f (x + s • y)) / (u - s) := by
        have hpos1 : 0 < t - s := sub_pos.mpr hst_lt
        have hpos2 : 0 < u - s := hus_pos
        have hle : (t - s : ℝ) ≤ u - s := sub_le_sub_right hu_t s
        have hmono' := hmono (a := ⟨t - s, hpos1⟩) (b := ⟨u - s, hpos2⟩) hle
        have hrew_t : x + s • y + (t - s) • y = x + t • y := by
          calc
            x + s • y + (t - s) • y = x + (s • y + (t - s) • y) := by
              simp [add_assoc]
            _ = x + (s + (t - s)) • y := by
              have hadd : s • y + (t - s) • y = (s + (t - s)) • y := by
                simpa using (add_smul s (t - s) y).symm
              simp [hadd]
            _ = x + t • y := by
              have hscalar : s + (t - s) = t := by ring
              simp [hscalar]
        have hrew_u : x + s • y + (u - s) • y = x + u • y := by
          calc
            x + s • y + (u - s) • y = x + (s • y + (u - s) • y) := by
              simp [add_assoc]
            _ = x + (s + (u - s)) • y := by
              have hadd : s • y + (u - s) • y = (s + (u - s)) • y := by
                simpa using (add_smul s (u - s) y).symm
              simp [hadd]
            _ = x + u • y := by
              have hscalar : s + (u - s) = u := by ring
              simp [hscalar]
        simpa [hrew_t, hrew_u, add_assoc] using hmono'
      have hquot' :
          v ≤ (f (x + u • y) - f (x + s • y)) / (u - s) := by
        simpa [v] using hquot
      have hdiff :
          v * (u - s) ≤ f (x + u • y) - f (x + s • y) := by
        exact (le_div_iff₀ hus_pos).1 hquot'
      have hlinear :
          f (x + u • y) ≥ f (x + s • y) + (u - s) * v := by
        linarith [hdiff, mul_comm v (u - s)]
      have hurs : (M - f (x + s • y)) / v ≤ u - s := by
        linarith
      have hineq : M - f (x + s • y) ≤ (u - s) * v := by
        have hmul := mul_le_mul_of_nonneg_right hurs (le_of_lt hvpos)
        have hvne : v ≠ 0 := ne_of_gt hvpos
        simpa [div_mul_eq_mul_div, hvne] using hmul
      have hM : M ≤ f (x + s • y) + (u - s) * v := by
        linarith
      have hfinal : M ≤ f (x + u • y) := le_trans hM hlinear
      exact (EReal.coe_le_coe_iff).2 hfinal
    have hlim_ge : ∀ M : ℝ,
        (M : EReal) ≤ Filter.liminf (fun t : ℝ => (f (x + t • y) : EReal)) Filter.atTop :=
      fun M =>
        Filter.le_liminf_of_le (f := Filter.atTop) (u := fun t : ℝ => (f (x + t • y) : EReal))
          (a := (M : EReal)) (h := hbound M)
    have hnot_top : Filter.liminf (fun t : ℝ => (f (x + t • y) : EReal)) Filter.atTop ≠
        (⊤ : EReal) := ne_of_lt hlim
    rcases (EReal.exists (p :=
        fun r => r = Filter.liminf (fun t : ℝ => (f (x + t • y) : EReal)) Filter.atTop)).1
      ⟨Filter.liminf (fun t : ℝ => (f (x + t • y) : EReal)) Filter.atTop, rfl⟩ with
      hbot | htop | hreal
    · have hcontr : (0 : EReal) ≤ (⊥ : EReal) := by simpa [hbot] using hlim_ge 0
      exact (not_le_of_gt (EReal.bot_lt_zero)) hcontr
    · exact (hnot_top htop.symm).elim
    · rcases hreal with ⟨r, hr⟩
      have hcontr : ((r + 1 : ℝ) : EReal) ≤ (r : EReal) := by
        simpa [hr] using hlim_ge (r + 1)
      have hcontr' : r + 1 ≤ r := (EReal.coe_le_coe_iff).1 hcontr
      linarith

/-- All ray functions are antitone iff the recession function is nonpositive. -/
lemma ray_antitone_all_iff_f0plus_le_zero_real {n : Nat}
    {f : (Fin n → Real) → Real} {f0_plus : (Fin n → Real) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (fun x => (f x : EReal)))
    (hf0_plus : ∀ y : Fin n → Real, f0_plus y = recessionIncrementSupOn Set.univ f y) {y : Fin n → Real} :
    (∀ x : Fin n → Real, Antitone (fun t : ℝ => f (x + t • y))) ↔ f0_plus y ≤ 0 := by
  have hrec :
      f0_plus y ≤ (0 : EReal) ↔
        ∀ x : Fin n → Real, ∀ t : ℝ, 0 < t →
          ((f (x + t • y) - f x) / t : Real) ≤ 0 :=
    recessionFunction_le_iff_ray (C := Set.univ) (f := f) (f0_plus := f0_plus) (hC := rfl) hf
      hf0_plus y 0
  simpa using
    (Function.ray_antitone_iff_diffQuotient_nonpos (f := f) (y := y)).trans hrec.symm

/-- For closed convex `f`, a ray antitone at one base point extends to all base points. -/
lemma ray_antitone_extend_closed_real {n : Nat} {f : (Fin n → Real) → Real} {y : Fin n → Real}
    (hclosed : ERealFunction.ClosedConvexFunction (fun x => (f x : EReal)))
    (hx :
      ∃ x ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) (fun x => (f x : EReal)),
        Antitone (fun t : ℝ => f (x + t • y))) :
    ∀ x : Fin n → Real, Antitone (fun t : ℝ => f (x + t • y)) := by
  rcases hx with ⟨x0, _, hanti⟩
  have hbound : ∀ t > 0, ((f (x0 + t • y) - f x0) / t : Real) ≤ 0 := by
    intro t ht
    have hstep : f (x0 + t • y) ≤ f x0 := by
      simpa using (hanti (a := 0) (b := t) (le_of_lt ht))
    have hdiff : f (x0 + t • y) - f x0 ≤ 0 := by linarith
    have hquot : (f (x0 + t • y) - f x0) / t ≤ (0 : Real) :=
      (div_le_iff₀ ht).2 (by simpa using hdiff)
    simpa using hquot
  have hbound_all :
      ∀ x : Fin n → Real, ∀ t : Real, 0 < t →
        ((f (x + t • y) - f x) / t : Real) ≤ 0 :=
    ray_bound_extend_closed (f := f) (x0 := x0) (y := y) (v := 0) hclosed hbound
  exact (Function.ray_antitone_iff_diffQuotient_nonpos (f := f) (y := y)).2 hbound_all

/-- For a proper convex real-valued function, a liminf below ⊤ at positive infinity
forces antitonicity along the entire affine parameter line through the given base point.
Antitonicity at every base point is equivalent to a nonpositive recession value. For a closed
function, antitonicity at one base point in the effective domain extends to all base points. -/
theorem recessionFunction_ray_antitone_iff {n : Nat}
    {f : (Fin n → Real) → Real} {f0_plus : (Fin n → Real) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (fun x => (f x : EReal)))
    (hf0_plus : ∀ y : Fin n → Real, f0_plus y = recessionIncrementSupOn Set.univ f y) {y : Fin n → Real} :
    (∀ x : Fin n → Real,
        Filter.liminf (fun t : ℝ => (f (x + t • y) : EReal)) Filter.atTop < (⊤ : EReal) →
          Antitone (fun t : ℝ => f (x + t • y))) ∧
      ((∀ x : Fin n → Real, Antitone (fun t : ℝ => f (x + t • y))) ↔ f0_plus y ≤ 0) ∧
      (ERealFunction.ClosedConvexFunction (fun x => (f x : EReal)) →
        (∃ x ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) (fun x => (f x : EReal)),
          Antitone (fun t : ℝ => f (x + t • y))) →
        ∀ x : Fin n → Real, Antitone (fun t : ℝ => f (x + t • y))) := by
  refine ⟨?hlim, ?hiff, ?hclosed⟩
  · intro x hx
    exact ray_antitone_of_liminf_lt_top_real (hf := hf) (x := x) (y := y) hx
  · exact ray_antitone_all_iff_f0plus_le_zero_real (hf := hf) (hf0_plus := hf0_plus) (y := y)
  · intro hclosed hx
    exact ray_antitone_extend_closed_real (f := f) (y := y) hclosed hx

/-- A uniform real upper bound along the affine parameter line gives a liminf below
⊤ at positive infinity. -/
lemma liminf_lt_top_of_ray_bounded_above {n : Nat} {f : (Fin n → Real) → Real}
    {x y : Fin n → Real} {α : Real}
    (hbound : ∀ t : ℝ, (f (x + t • y) : EReal) ≤ (α : EReal)) :
    Filter.liminf (fun t : ℝ => (f (x + t • y) : EReal)) Filter.atTop < (⊤ : EReal) := by
  have hfreq :
      ∃ᶠ t in Filter.atTop, (f (x + t • y) : EReal) ≤ (α : EReal) :=
    Filter.Frequently.of_forall hbound
  have hlim_le :
      Filter.liminf (fun t : ℝ => (f (x + t • y) : EReal)) Filter.atTop ≤ (α : EReal) :=
    Filter.liminf_le_of_frequently_le' hfreq
  exact lt_of_le_of_lt hlim_le (by simp)

/-- For a proper convex real-valued function, the affine parameter functions in direction
y are constant at every base point if and only if the recession values at y and -y are
both nonpositive. If the function is closed, a uniform real upper bound along one entire
affine line in direction y implies both recession inequalities. -/
theorem recessionFunction_ray_const_iff {n : Nat}
    {f : (Fin n → Real) → Real} {f0_plus : (Fin n → Real) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (fun x => (f x : EReal)))
    (hf0_plus : ∀ y : Fin n → Real, f0_plus y = recessionIncrementSupOn Set.univ f y) {y : Fin n → Real} :
    ((∀ x : Fin n → Real, ∀ s t : ℝ, f (x + s • y) = f (x + t • y)) ↔
        f0_plus y ≤ 0 ∧ f0_plus (-y) ≤ 0) ∧
      (ERealFunction.ClosedConvexFunction (fun x => (f x : EReal)) →
        (∃ x : Fin n → Real, ∃ α : Real, ∀ t : Real, f (x + t • y) ≤ (α : EReal)) →
        f0_plus y ≤ 0 ∧ f0_plus (-y) ≤ 0) := by
  have htheorem_y :=
    recessionFunction_ray_antitone_iff (hf := hf) (hf0_plus := hf0_plus) (y := y)
  have htheorem_neg :=
    recessionFunction_ray_antitone_iff (hf := hf) (hf0_plus := hf0_plus) (y := -y)
  refine ⟨?hconst, ?hclosed⟩
  · constructor
    · intro hconst
      have hanti_pair :=
        (Function.ray_const_iff_antitone_antitone_neg (f := f) (y := y)).1 hconst
      have hy : f0_plus y ≤ 0 := (htheorem_y.2.1).1 hanti_pair.1
      have hyneg : f0_plus (-y) ≤ 0 := (htheorem_neg.2.1).1 hanti_pair.2
      exact ⟨hy, hyneg⟩
    · intro hineq
      have hanti_pair :
          (∀ x : Fin n → Real, Antitone (fun t : ℝ => f (x + t • y))) ∧
            (∀ x : Fin n → Real, Antitone (fun t : ℝ => f (x + t • (-y)))) := by
        refine ⟨(htheorem_y.2.1).2 hineq.1, (htheorem_neg.2.1).2 hineq.2⟩
      exact (Function.ray_const_iff_antitone_antitone_neg (f := f) (y := y)).2 hanti_pair
  · intro hclosed hbound
    rcases hbound with ⟨x0, α, hbound⟩
    have hlim :
        Filter.liminf (fun t : ℝ => (f (x0 + t • y) : EReal)) Filter.atTop < (⊤ : EReal) :=
      liminf_lt_top_of_ray_bounded_above (f := f) (x := x0) (y := y) (α := α) hbound
    have hanti_x0 : Antitone (fun t : ℝ => f (x0 + t • y)) :=
      htheorem_y.1 x0 hlim
    have hx0mem :
        x0 ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) (fun x => (f x : EReal)) := by
      rw [effectiveDomain_univ_coe_real]
      exact Set.mem_univ x0
    have hanti_all :
        ∀ x : Fin n → Real, Antitone (fun t : ℝ => f (x + t • y)) :=
      htheorem_y.2.2 hclosed ⟨x0, hx0mem, hanti_x0⟩
    have hy : f0_plus y ≤ 0 := (htheorem_y.2.1).1 hanti_all
    have hbound_neg : ∀ t : ℝ, (f (x0 + t • (-y)) : EReal) ≤ (α : EReal) := by
      intro t
      have h' := hbound (-t)
      simpa [smul_neg, neg_smul, neg_neg] using h'
    have hlim_neg :
        Filter.liminf (fun t : ℝ => (f (x0 + t • (-y)) : EReal)) Filter.atTop < (⊤ : EReal) :=
      liminf_lt_top_of_ray_bounded_above (f := f) (x := x0) (y := -y) (α := α) hbound_neg
    have hanti_x0_neg : Antitone (fun t : ℝ => f (x0 + t • (-y))) :=
      htheorem_neg.1 x0 hlim_neg
    have hanti_all_neg :
        ∀ x : Fin n → Real, Antitone (fun t : ℝ => f (x + t • (-y))) :=
      htheorem_neg.2.2 hclosed ⟨x0, hx0mem, hanti_x0_neg⟩
    have hyneg : f0_plus (-y) ≤ 0 := (htheorem_neg.2.1).1 hanti_all_neg
    exact ⟨hy, hyneg⟩

/-- The recession value of a real-valued function in direction `y` is the supremum of the
translated increments `f (x + y) - f x` over all base points `x`. -/
@[expose] noncomputable def Function.recessionFunction {E : Type*} [Add E]
    (f : E → ℝ) : E → EReal :=
  recessionIncrementSupOn Set.univ f

/-- The whole-space recession function is the unrestricted supremum of real increments,
viewed in the extended reals. -/
theorem Function.recessionFunction_apply {E : Type*} [Add E] (f : E → ℝ) (y : E) :
    f.recessionFunction y = sSup {r : EReal | ∃ x, r = ((f (x + y) - f x : ℝ) : EReal)} := by
  simp [Function.recessionFunction, recessionIncrementSupOn]

/-- The recession function is finite everywhere when every recession value is a real coercion. -/
@[expose] def Function.RecessionFunctionFiniteEverywhere {E : Type*} [Add E] (f : E → ℝ) : Prop :=
  ∀ y, ∃ r : ℝ, f.recessionFunction y = (r : EReal)

/-- Any translated increment is bounded above by the recession value in that direction. -/
theorem Function.sub_le_recessionFunction {E : Type*} [Add E] {f : E → ℝ} (x y : E) :
    ((f (x + y) - f x : ℝ) : EReal) ≤ f.recessionFunction y := by
  rw [Function.recessionFunction_apply]
  exact le_sSup ⟨x, rfl⟩

/-- The recession value in the zero direction is zero. -/
theorem Function.recessionFunction_zero {E : Type*} [AddZeroClass E] {f : E → ℝ} :
    f.recessionFunction 0 = 0 := by
  refine le_antisymm ?_ ?_
  · rw [Function.recessionFunction_apply]
    refine sSup_le ?_
    rintro _ ⟨x, rfl⟩
    simp
  · simpa using (Function.sub_le_recessionFunction (f := f) 0 0)

/-- On a nonempty domain, a real increment gives a finite lower bound for each recession value. -/
theorem Function.recessionFunction_ne_bot {E : Type*} [Add E] [Nonempty E]
    (f : E → ℝ) (y : E) : f.recessionFunction y ≠ ⊥ := by
  obtain ⟨x⟩ := ‹Nonempty E›
  exact (lt_of_lt_of_le (EReal.bot_lt_coe _) (Function.sub_le_recessionFunction (f := f) x y)).ne'

/-- For a finite convex function on a Euclidean space, the difference quotient
`(f (t • y) - f 0) / t` converges in the extended reals to the recession value in direction
`y` as the real parameter `t` tends to infinity. -/
lemma ConvexOn.tendsto_div_sub_to_recessionFunction {n : ℕ}
    {f : EuclideanSpace Real (Fin n) → Real}
    (hf : ConvexOn ℝ (Set.univ : Set (EuclideanSpace Real (Fin n))) f) :
    ∀ y : EuclideanSpace Real (Fin n),
      Filter.Tendsto (fun t : ℝ => (((f (t • y) - f 0) / t : Real) : EReal)) Filter.atTop
        (nhds (Function.recessionFunction f y)) := by
  intro y
  let F : (Fin n → ℝ) → ℝ := fun x => f (WithLp.toLp (p := 2) x)
  let f0 : (Fin n → ℝ) → EReal := fun y => Function.recessionFunction f (WithLp.toLp (p := 2) y)
  have hFproper : ProperConvexFunctionOn Set.univ (fun x => (F x : EReal)) :=
    hf.properConvexFunctionOn_coe_comp_toLp
  -- The coordinate map is surjective and preserves addition, so both sets of increments agree.
  have hf0_plus (y : Fin n → ℝ) : f0 y = recessionIncrementSupOn Set.univ F y := by
    change Function.recessionFunction f (WithLp.toLp (p := 2) y) = _
    rw [Function.recessionFunction_apply, recessionIncrementSupOn]
    congr 1
    ext r
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(x : Fin n → ℝ), Set.mem_univ _, by simp [F, WithLp.toLp_ofLp]⟩
    · rintro ⟨x, -, rfl⟩
      exact ⟨WithLp.toLp (p := 2) x, by simp [F]⟩
  have hprops := ERealFunction.recessionIncrementSupOn_properties hFproper rfl hf0_plus
  have hclosedF : ERealFunction.ClosedConvexFunction (fun x => (F x : EReal)) :=
    hf.closedConvexFunction_coe_comp_toLp
  have htend := (hprops.2.2.2 hclosedF).2 0 (Set.mem_univ _) (y : Fin n → ℝ)
  simpa [F, f0, WithLp.toLp_ofLp] using htend.2

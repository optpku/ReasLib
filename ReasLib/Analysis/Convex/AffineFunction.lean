/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.FunctionOn
import ReasLib.Analysis.Convex.Affine
public import ReasLib.LinearAlgebra.Pi
public import ReasLib.Analysis.Convex.ProperFunctionOn
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Affine functions on real coordinate spaces

An affine function on the whole coordinate space with values in `EReal`
preserves affine combinations and can be written as a real dot product
plus a constant, followed by coercion to `EReal`. The linear part is
obtained by subtracting the value at the origin.

The module also proves proper convexity for these dot-product formulas
and for bundled real-valued affine maps coerced to `EReal`.
-/

public section

open scoped BigOperators Matrix

/-- The extended-real coercion of a real coordinate linear functional plus a
constant preserves affine combinations with arbitrary weights `1 - t` and `t`. -/
lemma coe_sum_mul_add_const_combo_eq {n : Nat} (a : Fin n → Real) (α t : Real)
    (x y : Fin n → Real) :
    ((Finset.univ.sum (fun i => ((1 - t) • x + t • y) i * a i) + α : Real) : EReal)
      = ((1 - t : Real) : EReal) * ((Finset.univ.sum (fun i => x i * a i) + α : Real) : EReal)
        + ((t : Real) : EReal) * ((Finset.univ.sum (fun i => y i * a i) + α : Real) : EReal) := by
  classical
  have hsum :
      Finset.univ.sum (fun i => ((1 - t) • x + t • y) i * a i)
        = (1 - t) * Finset.univ.sum (fun i => x i * a i)
          + t * Finset.univ.sum (fun i => y i * a i) := by
    classical
    calc
      Finset.univ.sum (fun i => ((1 - t) • x + t • y) i * a i)
          = Finset.univ.sum (fun i => ((1 - t) * x i + t * y i) * a i) := by
              simp [Pi.add_apply, Pi.smul_apply]
      _ = Finset.univ.sum (fun i => ((1 - t) * x i) * a i + (t * y i) * a i) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              ring
      _ = Finset.univ.sum (fun i => ((1 - t) * x i) * a i)
            + Finset.univ.sum (fun i => (t * y i) * a i) := by
              simp [Finset.sum_add_distrib]
      _ = (1 - t) * Finset.univ.sum (fun i => x i * a i)
            + t * Finset.univ.sum (fun i => y i * a i) := by
              have h1 :
                  Finset.univ.sum (fun i => ((1 - t) * x i) * a i)
                    = (1 - t) * Finset.univ.sum (fun i => x i * a i) := by
                  calc
                    Finset.univ.sum (fun i => ((1 - t) * x i) * a i)
                        = Finset.univ.sum (fun i => (1 - t) * (x i * a i)) := by
                            refine Finset.sum_congr rfl ?_
                            intro i hi
                            ring
                    _ = (1 - t) * Finset.univ.sum (fun i => x i * a i) := by
                            simpa using (Finset.mul_sum (s := Finset.univ)
                              (f := fun i => x i * a i) (a := (1 - t))).symm
              have h2 :
                  Finset.univ.sum (fun i => (t * y i) * a i)
                    = t * Finset.univ.sum (fun i => y i * a i) := by
                  calc
                    Finset.univ.sum (fun i => (t * y i) * a i)
                        = Finset.univ.sum (fun i => t * (y i * a i)) := by
                            refine Finset.sum_congr rfl ?_
                            intro i hi
                            ring
                    _ = t * Finset.univ.sum (fun i => y i * a i) := by
                            simpa using (Finset.mul_sum (s := Finset.univ)
                              (f := fun i => y i * a i) (a := t)).symm
              simp [h1, h2]
  have hreal :
      Finset.univ.sum (fun i => ((1 - t) • x + t • y) i * a i) + α
        = (1 - t) * (Finset.univ.sum (fun i => x i * a i) + α)
          + t * (Finset.univ.sum (fun i => y i * a i) + α) := by
    calc
      Finset.univ.sum (fun i => ((1 - t) • x + t • y) i * a i) + α
          = ((1 - t) * Finset.univ.sum (fun i => x i * a i)
              + t * Finset.univ.sum (fun i => y i * a i)) + α := by
                simpa using congrArg (fun r => r + α) hsum
      _ = (1 - t) * (Finset.univ.sum (fun i => x i * a i) + α)
            + t * (Finset.univ.sum (fun i => y i * a i) + α) := by
              ring
  have hcoe :
      ((Finset.univ.sum (fun i => ((1 - t) • x + t • y) i * a i) + α : Real) : EReal)
        = (( (1 - t) * (Finset.univ.sum (fun i => x i * a i) + α)
              + t * (Finset.univ.sum (fun i => y i * a i) + α) : Real) : EReal) := by
      simpa using congrArg (fun r : Real => (r : EReal)) hreal
  calc
    ((Finset.univ.sum (fun i => ((1 - t) • x + t • y) i * a i) + α : Real) : EReal)
        = (( (1 - t) * (Finset.univ.sum (fun i => x i * a i) + α)
              + t * (Finset.univ.sum (fun i => y i * a i) + α) : Real) : EReal) := hcoe
    _ = ((1 - t : Real) : EReal) * ((Finset.univ.sum (fun i => x i * a i) + α : Real) : EReal)
          + ((t : Real) : EReal) * ((Finset.univ.sum (fun i => y i * a i) + α : Real) : EReal) := by
        simp

/-- The extended-real coercion of a real coordinate linear functional plus a
constant is affine on the whole coordinate space. -/
lemma affineFunctionOn_univ_inner_add_const {n : Nat} (a : Fin n → Real) (α : Real) :
    AffineFunctionOn (Set.univ) (fun x : Fin n → Real =>
      ((Finset.univ.sum (fun i => x i * a i) + α : Real) : EReal)) := by
  let A : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => ∑ i, x i * a i
      map_add' := by
        intro x y
        simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] }
  let g : (Fin n → ℝ) → ℝ := fun x => A x + α
  change AffineFunctionOn Set.univ (fun x => (g x : EReal))
  have hc : ConvexOn ℝ Set.univ g := (A.convexOn convex_univ).add_const α
  have hd : ConcaveOn ℝ Set.univ g := (A.concaveOn convex_univ).add_const α
  refine ⟨fun x _ => ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩,
    convexFunctionOn_of_convexOn_real hc, ?_⟩
  simpa only [EReal.coe_le_coe_iff] using hd.convex_hypograph

/-- Affine functions on `Set.univ` agree with convex combinations. -/
lemma affineFunctionOn_univ_eq_combo {n : Nat} {f : (Fin n → Real) → EReal}
    (hf : AffineFunctionOn (Set.univ) f) :
    ∀ x y t, 0 ≤ t → t ≤ 1 →
      f ((1 - t) • x + t • y) =
        ((1 - t : Real) : EReal) * f x + ((t : Real) : EReal) * f y := by
  intro x y t ht0 ht1
  let g : (Fin n → ℝ) → ℝ := fun z => (f z).toReal
  have hcoe (z : Fin n → ℝ) : (g z : EReal) = f z :=
    EReal.coe_toReal (hf.1 z (Set.mem_univ z)).2 (hf.1 z (Set.mem_univ z)).1
  have hle (z : Fin n → ℝ) : f z ≤ (g z : EReal) := (hcoe z).ge
  have hge (z : Fin n → ℝ) : (g z : EReal) ≤ f z := (hcoe z).le
  have hepi := convex_combo_mem_epigraph_aux hf.2.1
    (epigraph_mem_of_le_aux (Set.mem_univ x) (hle x))
    (epigraph_mem_of_le_aux (Set.mem_univ y) (hle y)) ht0 ht1
  have hupper := (epigraph_combo_proj_aux hepi).2
  have hx : (x, g x) ∈ {p : (Fin n → ℝ) × ℝ | p.1 ∈ Set.univ ∧ (p.2 : EReal) ≤ f p.1} :=
    ⟨Set.mem_univ x, hge x⟩
  have hy : (y, g y) ∈ {p : (Fin n → ℝ) × ℝ | p.1 ∈ Set.univ ∧ (p.2 : EReal) ≤ f p.1} :=
    ⟨Set.mem_univ y, hge y⟩
  have hlower := (hf.2.2 hx hy (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)).2
  have heq : f ((1 - t) • x + t • y) = (((1 - t) * g x + t * g y : ℝ) : EReal) :=
    le_antisymm hupper (by simpa only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] using hlower)
  rw [heq, EReal.coe_add, EReal.coe_mul, EReal.coe_mul, hcoe, hcoe]

/-- Subtracting the value at `0` gives a linear map for an affine function. -/
lemma affineFunctionOn_univ_toReal_linearMap {n : Nat} {f : (Fin n → Real) → EReal}
    (hf : AffineFunctionOn (Set.univ) f) :
    ∃ A : (Fin n → Real) →ₗ[Real] Real, ∀ x, (f x).toReal = A x + (f 0).toReal := by
  classical
  let g : (Fin n → Real) → Real := fun x => (f x).toReal
  have hfin : ∀ z, f z ≠ ⊥ ∧ f z ≠ ⊤ := by
    intro z
    simpa [Set.mem_univ] using (hf.1 z (by simp))
  have hcombo :
      ∀ x y t, 0 ≤ t → t ≤ 1 →
        g ((1 - t) • x + t • y) = (1 - t) * g x + t * g y := by
    intro x y t ht0 ht1
    have hE :=
      affineFunctionOn_univ_eq_combo (f := f) hf x y t ht0 ht1
    have hx_coe : (g x : EReal) = f x := by
      simpa [g] using (EReal.coe_toReal (x := f x) (hx := (hfin x).2) (h'x := (hfin x).1))
    have hy_coe : (g y : EReal) = f y := by
      simpa [g] using (EReal.coe_toReal (x := f y) (hx := (hfin y).2) (h'x := (hfin y).1))
    rw [← hx_coe, ← hy_coe, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hE
    simpa only [EReal.toReal_coe, g] using congrArg EReal.toReal hE
  let h : (Fin n → Real) → Real := fun x => g x - g 0
  have h_zero : h 0 = 0 := by simp [h]
  have hsmul_unit : ∀ t x, 0 ≤ t → t ≤ 1 → h (t • x) = t * h x := by
    intro t x ht0 ht1
    have h0 := hcombo 0 x t ht0 ht1
    have h0' : g (t • x) = (1 - t) * g 0 + t * g x := by
      simpa [smul_eq_mul] using h0
    calc
      h (t • x) = g (t • x) - g 0 := by simp [h]
      _ = (1 - t) * g 0 + t * g x - g 0 := by simp [h0']
      _ = t * (g x - g 0) := by ring
      _ = t * h x := by simp [h]
  have hadd : ∀ x y, h (x + y) = h x + h y := by
    intro x y
    have hhalf : (1 - (2⁻¹ : Real)) = (2⁻¹ : Real) := by norm_num
    have hxy :
        g ((2⁻¹ : Real) • x + (2⁻¹ : Real) • y)
          = (2⁻¹ : Real) * g x + (2⁻¹ : Real) * g y := by
      have hxy0 :=
        hcombo x y (2⁻¹ : Real) (by norm_num) (by norm_num)
      simpa [hhalf] using hxy0
    have hxy' :
        g ((2⁻¹ : Real) • x + (2⁻¹ : Real) • y)
          = (2⁻¹ : Real) * g (x + y) + (2⁻¹ : Real) * g 0 := by
      have hxy0 :=
        hcombo (x + y) 0 (2⁻¹ : Real) (by norm_num) (by norm_num)
      simpa [hhalf, smul_add, add_smul, smul_eq_mul] using hxy0
    have hsum :
        (2⁻¹ : Real) * g x + (2⁻¹ : Real) * g y
          = (2⁻¹ : Real) * g (x + y) + (2⁻¹ : Real) * g 0 := by
      exact hxy.symm.trans hxy'
    have hsum' : g (x + y) = g x + g y - g 0 := by
      linarith [hsum]
    simp [h, hsum', sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  have hsmul_nonneg : ∀ t x, 0 ≤ t → h (t • x) = t * h x := by
    intro t x ht0
    by_cases ht : t = 0
    · simp [ht, h]
    obtain ⟨n, hn⟩ := exists_nat_ge t
    have hn0' : n ≠ 0 := by
      intro hn0'
      have : t ≤ (0 : Real) := by simpa [hn0'] using hn
      exact ht (le_antisymm this ht0)
    have hn0 : (n : Real) ≠ 0 := by exact_mod_cast hn0'
    have hnpos : 0 < (n : Real) := by
      exact_mod_cast (Nat.pos_of_ne_zero hn0')
    have hs0 : 0 ≤ t / n := by
      have hn0' : 0 ≤ (n : Real) := by exact_mod_cast (Nat.zero_le n)
      exact div_nonneg ht0 hn0'
    have hs1 : t / n ≤ 1 := by
      have h : t ≤ (n : Real) := by simpa using hn
      exact (div_le_one (a := t) (b := (n : Real)) hnpos).2 h
    have hsn : (n : Real) * (t / n) = t := by
      simpa using (mul_div_cancel₀ t hn0)
    have hnat : ∀ n : Nat, ∀ x, h ((n : Real) • x) = (n : Real) * h x := by
      intro n x
      have hnat' : h (n • x) = (n : Real) * h x := by
        induction n with
        | zero =>
            simp [h_zero]
        | succ n ih =>
            calc
              h ((Nat.succ n) • x) = h (n • x + x) := by
                simp [Nat.succ_eq_add_one, add_smul]
              _ = h (n • x) + h x := hadd _ _
              _ = (n : Real) * h x + h x := by rw [ih]
              _ = (Nat.succ n : Real) * h x := by
                simp [Nat.cast_succ, add_mul, add_comm]
      simpa [Nat.cast_smul_eq_nsmul] using hnat'
    have htdecomp : t • x = (n : Real) • ((t / n) • x) := by
      have htdecomp' :
          (n : Real) • ((t / n) • x) = t • x := by
        calc
          (n : Real) • ((t / n) • x) = ((n : Real) * (t / n)) • x := by
            simp [smul_smul]
          _ = t • x := by simp [hsn]
      simpa using htdecomp'.symm
    calc
      h (t • x) = h ((n : Real) • ((t / n) • x)) := by
        simp [htdecomp]
      _ = (n : Real) * h ((t / n) • x) := hnat n _
      _ = (n : Real) * ((t / n) * h x) := by
        simp [hsmul_unit, hs0, hs1]
      _ = ((n : Real) * (t / n)) * h x := by ring
      _ = t * h x := by simp [hsn]
  have hsmul : ∀ t x, h (t • x) = t * h x := by
    intro t x
    by_cases ht0 : 0 ≤ t
    · exact hsmul_nonneg t x ht0
    · have ht0' : 0 ≤ -t := by linarith
      have hneg : h (-x) = -h x := by
        have hsum := hadd x (-x)
        have hsum' : h x + h (-x) = 0 := by
          simpa [h_zero] using hsum.symm
        linarith [hsum']
      calc
        h (t • x) = h ((-t) • (-x)) := by
          simp [smul_neg, neg_smul]
        _ = (-t) * h (-x) := hsmul_nonneg (-t) (-x) ht0'
        _ = t * h x := by
          simp [hneg]
  refine ⟨
    { toFun := h
      map_add' := hadd
      map_smul' := hsmul }, ?_⟩
  intro x
  simp [h, g]

/-- Every extended-real-valued affine function on the whole real coordinate
space has the form `x ↦ ⟪x, a⟫ + α` for a real vector `a` and a constant `α`. -/
lemma affineFunctionOn_univ_exists_inner_add_const {n : Nat}
    {f : (Fin n → Real) → EReal} (hf : AffineFunctionOn (Set.univ) f) :
    ∃ a : Fin n → Real, ∃ α : Real, ∀ x,
      f x = ((Finset.univ.sum (fun i => x i * a i) + α : Real) : EReal) := by
  obtain ⟨A, hA⟩ := affineFunctionOn_univ_toReal_linearMap hf
  refine ⟨fun i => A (fun j => if j = i then 1 else 0), (f 0).toReal, fun x => ?_⟩
  have hfin := hf.1 x (Set.mem_univ x)
  calc
    f x = ((f x).toReal : EReal) := (EReal.coe_toReal hfin.2 hfin.1).symm
    _ = ((A x + (f 0).toReal : ℝ) : EReal) := congrArg (fun r : ℝ => (r : EReal)) (hA x)
    _ = _ := by rw [A.pi_apply_eq_sum_mul_univ x]

/-- The real affine function `x ↦ x ⬝ᵥ v + α`, coerced to `EReal`, is proper convex
on the whole coordinate space. -/
lemma properConvexFunctionOn_affine_dotProduct {n : Nat} (v : Fin n → Real) (α : Real) :
    ProperConvexFunctionOn (Set.univ : Set (Fin n → Real))
      (fun x => ((x ⬝ᵥ v + α : Real) : EReal)) := by
  refine ⟨(affineFunctionOn_univ_inner_add_const v α).2.1, ?_, ?_⟩
  · exact ⟨(0, α), mem_epigraph_univ_iff.mpr (by simp)⟩
  · intro x _
    exact EReal.coe_ne_bot _

/-- The affine functional `x ↦ x ⬝ᵥ b - μ`, coerced to `EReal`, is convex on the whole
real coordinate space. -/
lemma convexFunctionOn_dotProduct_sub_const {n : ℕ} (b : Fin n → ℝ) (μ : ℝ) :
    ConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
      (fun x => ((x ⬝ᵥ b - μ : ℝ) : EReal)) := by
  simpa only [sub_eq_add_neg] using (properConvexFunctionOn_affine_dotProduct b (-μ)).1

/-- The extended-real coercion of a real-valued affine map on coordinate space is
proper convex on the whole space. -/
theorem AffineMap.properConvexFunctionOn_coe {n : ℕ} (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    ProperConvexFunctionOn Set.univ (fun x => (g x : EReal)) := by
  refine ⟨convexFunctionOn_of_convexOn_real (g.convexOn convex_univ), ?_, ?_⟩
  · exact ⟨(0, g 0), mem_epigraph_univ_iff.mpr le_rfl⟩
  · intro x _
    exact EReal.coe_ne_bot _

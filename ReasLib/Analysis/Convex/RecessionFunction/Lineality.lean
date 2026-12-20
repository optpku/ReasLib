/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.EuclideanEpigraph
public import ReasLib.Analysis.Convex.RecessionCone.Basic
public import ReasLib.Analysis.Convex.RecessionFunction
public import ReasLib.Analysis.Convex.RecessionFunction.Real
import ReasLib.Analysis.Convex.RayOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linearity directions of recession functions

For a proper convex real-valued function on real coordinate space, translation
along `y` with constant slope `v` is equivalent to `(y, v)` belonging to
the lineality space of the Euclidean epigraph. It is also equivalent to the
recession slopes in directions `y` and `-y` being `v` and `-v`. For a
closed function, affineness along one whole line in direction `y` gives the
same slope along every parallel line.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 8.
-/

public section

open scoped Pointwise RealInnerProductSpace

namespace ERealFunction

/-- The recession linearity space consists of the directions where recession is below
positive infinity and its value is the negative of its value in the opposite direction. -/
@[expose] def recessionLinearitySpace {F : Type*} [AddCommGroup F] (f : F → EReal) : Set F :=
  {y | recessionFunctionEReal f y ≠ ⊤ ∧ -recessionFunctionEReal f (-y) = recessionFunctionEReal f y}

/-- Membership in the recession linearity space requires a recession value below
positive infinity and symmetry under reversing the direction and negating the value. -/
theorem mem_recessionLinearitySpace_iff {F : Type*} [AddCommGroup F] (f : F → EReal) (y : F) :
    y ∈ recessionLinearitySpace f ↔
      recessionFunctionEReal f y ≠ ⊤ ∧
        -recessionFunctionEReal f (-y) = recessionFunctionEReal f y :=
  Iff.rfl

end ERealFunction

/-- An encoded pair `(y, v)` is a recession direction of the Euclidean epigraph
exactly when every nonnegative step in direction `y` increases the function by at most
the step length times `v`. -/
lemma mem_rayRecessionCone_euclideanEpigraph_iff {n : Nat}
    {f : (Fin n → Real) → Real} {y : Fin n → Real} {v : Real} :
    (let eN : (Fin n → Real) ≃ᵃ[Real] EuclideanSpace Real (Fin n) :=
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm.toLinearEquiv.toAffineEquiv
    let e1 : Real ≃ᵃ[Real] EuclideanSpace Real (Fin 1) :=
      ((ContinuousLinearEquiv.funUnique (ι := Fin 1) (R := Real) (M := Real)).symm.toLinearEquiv.trans
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm.toLinearEquiv).toAffineEquiv
    let g : (Fin n → Real) × Real ≃ᵃ[Real]
        (EuclideanSpace Real (Fin n) × EuclideanSpace Real (Fin 1)) :=
      AffineEquiv.prodCongr eN e1
    let epi : Set (EuclideanSpace Real (Fin (n + 1))) :=
      euclideanEpigraph (fun x => (f x : EReal))
    let yv : EuclideanSpace Real (Fin (n + 1)) :=
      (appendAffineEquiv n 1) (g (y, v))
    yv ∈ Set.rayRecessionCone ℝ epi) ↔
      ∀ x : Fin n → Real, ∀ t : Real, 0 ≤ t → f (x + t • y) ≤ f x + t * v := by
  classical
  let eN : (Fin n → Real) ≃ᵃ[Real] EuclideanSpace Real (Fin n) :=
    (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm.toLinearEquiv.toAffineEquiv
  let e1 : Real ≃ᵃ[Real] EuclideanSpace Real (Fin 1) :=
    ((ContinuousLinearEquiv.funUnique (ι := Fin 1) (R := Real) (M := Real)).symm.toLinearEquiv.trans
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm.toLinearEquiv).toAffineEquiv
  let g : (Fin n → Real) × Real ≃ᵃ[Real]
      (EuclideanSpace Real (Fin n) × EuclideanSpace Real (Fin 1)) :=
    AffineEquiv.prodCongr eN e1
  let embed : (Fin n → Real) × Real → EuclideanSpace Real (Fin (n + 1)) :=
    fun p => appendAffineEquiv n 1 (g p)
  let dir : (Fin n → Real) × Real → EuclideanSpace Real (Fin (n + 1)) :=
    fun q => (appendAffineEquiv n 1).linear (g.linear q)
  let epi : Set (EuclideanSpace Real (Fin (n + 1))) :=
    (appendAffineEquiv n 1) ''
      (g '' epigraph (S := (Set.univ : Set (Fin n → Real))) (fun x => (f x : EReal)))
  let yv : EuclideanSpace Real (Fin (n + 1)) :=
    (appendAffineEquiv n 1) (g (y, v))
  have hlin_append :
      ∀ u, appendAffineEquiv n 1 u = (appendAffineEquiv n 1).linear u := by
    intro u
    have h := congrArg (fun f => f u) (appendAffineEquiv_eq_linear_toAffineEquiv n 1)
    simpa using h
  have hlin_g : ∀ u, g u = g.linear u := by
    intro u
    have hmap := g.map_vadd (0 : (Fin n → Real) × Real) u
    have h0 : g (0 : (Fin n → Real) × Real) = 0 := by
      simp [g, eN, e1]
    simpa [h0, vadd_eq_add] using hmap
  have hyv_eq : yv = dir (y, v) := by
    simp [yv, dir, hlin_append, hlin_g]
  have hdir_eq :
      ∀ p q : (Fin n → Real) × Real, ∀ t : Real,
        embed (p + t • q) = embed p + t • dir q := by
    intro p q t
    simpa [embed, dir, g, eN, e1] using
      (embedded_epigraph_add_smul (n := n) p q t)
  have h :
      (yv ∈ Set.rayRecessionCone ℝ epi) ↔
        ∀ x : Fin n → Real, ∀ t : Real, 0 ≤ t → f (x + t • y) ≤ f x + t * v := by
    constructor
    · intro hyv x t ht
      have hx_mem : embed (x, f x) ∈ epi := by
        refine ⟨g (x, f x), ?_, rfl⟩
        refine ⟨(x, f x), ?_, rfl⟩
        exact (mem_epigraph_univ_iff).2 (by simp)
      have hmem := Set.mem_rayRecessionCone_iff.mp hyv hx_mem t ht
      have hmem' : embed (x + t • y, f x + t * v) ∈ epi := by
        have hmem'' : embed (x, f x) + t • dir (y, v) ∈ epi := by
          simpa [hyv_eq] using hmem
        have hdir := hdir_eq (x, f x) (y, v) t
        have hdir' :
            embed (x, f x) + t • dir (y, v) = embed (x + t • y, f x + t * v) := by
          simpa using hdir.symm
        simpa [hdir'] using hmem''
      have hmem_epi :
          (x + t • y, f x + t * v) ∈
            epigraph (Set.univ : Set (Fin n → Real)) (fun x => (f x : EReal)) := by
        rcases hmem' with ⟨p, hp, hp_eq⟩
        have hp_eq' : p = g (x + t • y, f x + t * v) := by
          apply (appendAffineEquiv n 1).injective
          simpa [embed] using hp_eq
        have hp' :
            g (x + t • y, f x + t * v) ∈
              g '' epigraph (Set.univ : Set (Fin n → Real)) (fun x => (f x : EReal)) := by
          simpa [hp_eq'] using hp
        rcases hp' with ⟨q, hq, hq_eq⟩
        have hq_eq' : q = (x + t • y, f x + t * v) := by
          exact g.injective hq_eq
        simpa [hq_eq'] using hq
      have hle_ereal :
          (f (x + t • y) : EReal) ≤ ((f x + t * v : Real) : EReal) :=
        (mem_epigraph_univ_iff).1 hmem_epi
      have hle_real : f (x + t • y) ≤ f x + t * v :=
        (EReal.coe_le_coe_iff).1 (by simpa using hle_ereal)
      exact hle_real
    · intro hineq
      apply Set.mem_rayRecessionCone_iff.mpr
      intro z hz t ht
      rcases hz with ⟨p, hp, rfl⟩
      rcases hp with ⟨q, hq, rfl⟩
      rcases q with ⟨x, μ⟩
      have hx_le :
          f x ≤ μ := by
        have hx_le_ereal : (f x : EReal) ≤ (μ : EReal) :=
          (mem_epigraph_univ_iff).1 hq
        exact (EReal.coe_le_coe_iff).1 (by simpa using hx_le_ereal)
      have hineq' : f (x + t • y) ≤ f x + t * v := hineq x t ht
      have hle : f (x + t • y) ≤ μ + t * v := by
        linarith
      have hmem_epi :
          (x + t • y, μ + t * v) ∈
            epigraph (Set.univ : Set (Fin n → Real)) (fun x => (f x : EReal)) := by
        exact (mem_epigraph_univ_iff).2 ((EReal.coe_le_coe_iff).2 hle)
      have hmem : embed (x + t • y, μ + t * v) ∈ epi := by
        refine ⟨g (x + t • y, μ + t * v), ?_, rfl⟩
        exact ⟨(x + t • y, μ + t * v), hmem_epi, rfl⟩
      have hdir := hdir_eq (x, μ) (y, v) t
      have hdir' :
          embed (x, μ) + t • dir (y, v) = embed (x + t • y, μ + t * v) := by
        simpa using hdir.symm
      have hmem' : embed (x, μ) + t • dir (y, v) ∈ epi := by
        simpa [hdir'] using hmem
      simpa [hyv_eq] using hmem'
  exact h

/-- If a closed convex real-valued function is affine with slope `a` on a whole line
through an effective-domain point, its recession increment suprema in the two signed
directions are `a` and `-a`. -/
lemma recession_eq_slope_of_affine_line {n : Nat}
    {f : (Fin n → Real) → Real} {f0_plus : (Fin n → Real) → Real}
    (hf0_plus :
      ∀ y : Fin n → Real,
        (f0_plus y : EReal) =
          recessionIncrementSupOn Set.univ f y)
    (hclosed : ERealFunction.ClosedConvexFunction (fun x => (f x : EReal))) :
    ∀ {x : Fin n → Real}
      (_hx :
        x ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) (fun x => (f x : EReal)))
      {y : Fin n → Real} {a b : Real},
      (∀ t : Real, f (x + t • y) = a * t + b) →
      f0_plus y = a ∧ f0_plus (-y) = -a := by
  classical
  intro x hx y a b h_affine
  have hx0 : f x = b := by
    have h0 := h_affine 0
    simpa using h0
  have hmain :
      ∀ {y : Fin n → Real} {a : Real},
        (∀ t : Real, f (x + t • y) = a * t + b) → f0_plus y = a := by
    intro y a h_affine'
    have hbound : ∀ t > 0, ((f (x + t • y) - f x) / t : Real) ≤ a := by
      intro t ht
      have hfx : f (x + t • y) = a * t + b := h_affine' t
      have hdiff' : f (x + t • y) - f x = a * t := by
        linarith [hfx, hx0]
      have hdiff : f (x + t • y) - f x = t * a := by
        simpa [mul_comm] using hdiff'
      have ht' : t ≠ 0 := ne_of_gt ht
      have hquot : ((f (x + t • y) - f x) / t : Real) = a := by
        calc
          ((f (x + t • y) - f x) / t : Real) = (t * a) / t := by
            simp [hdiff]
          _ = a := by
            field_simp [ht']
      exact le_of_eq hquot
    have hbound_all :
        ∀ x' : Fin n → Real, ∀ t : Real, 0 < t →
          ((f (x' + t • y) - f x') / t : Real) ≤ a :=
      ray_bound_extend_closed (f := f) (x0 := x) (y := y) (v := a) hclosed hbound
    have hbound_one : ∀ x' : Fin n → Real, f (x' + y) - f x' ≤ a := by
      intro x'
      have h := hbound_all x' 1 (by exact zero_lt_one)
      simpa using h
    have hle_ereal : (f0_plus y : EReal) ≤ (a : EReal) :=
      (recessionFunction_le_iff hf0_plus y a).2
        (fun x' _ => EReal.coe_le_coe_iff.mpr (hbound_one x'))
    have hdiff1 : f (x + y) - f x = a := by
      have hfx1 : f (x + (1 : Real) • y) = a * 1 + b := h_affine' 1
      have hfx1' : f (x + y) = a + b := by
        simpa using hfx1
      linarith [hfx1', hx0]
    have hge_ereal : (a : EReal) ≤ (f0_plus y : EReal) := by
      have hmem :
          ((f (x + y) - f x : Real) : EReal) ∈
            { r : EReal | ∃ x' ∈ (Set.univ : Set (Fin n → Real)),
              r = ((f (x' + y) - f x' : Real) : EReal) } := by
        exact ⟨x, by simp, rfl⟩
      have hle := le_sSup hmem
      rw [hf0_plus y, recessionIncrementSupOn]
      simpa only [hdiff1] using hle
    have hle : f0_plus y ≤ a := (EReal.coe_le_coe_iff).1 hle_ereal
    have hge : a ≤ f0_plus y := (EReal.coe_le_coe_iff).1 hge_ereal
    exact le_antisymm hle hge
  have hy : f0_plus y = a := hmain (y := y) (a := a) h_affine
  have h_affine_neg : ∀ t : Real, f (x + t • (-y)) = (-a) * t + b := by
    intro t
    have h := h_affine (-t)
    simpa [smul_neg, neg_smul, mul_neg, neg_mul, add_comm, add_left_comm, add_assoc] using h
  have hyneg : f0_plus (-y) = -a := hmain (y := -y) (a := -a) h_affine_neg
  exact ⟨hy, hyneg⟩

/-- For a proper convex real-valued function, affine translation in a direction `y`
with slope `v` is equivalent to the encoded pair `(y, v)` lying in the Euclidean
epigraph lineality space, and to the two recession slopes being `v` and `-v`. If
the function is closed, affineness on one whole line through an effective-domain point
implies these conditions with slope given by the recession increment supremum at `y`. -/
theorem properConvexFunction_lineality_equiv {n : Nat}
    {f : (Fin n → Real) → Real} {f0_plus : (Fin n → Real) → Real}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (fun x => (f x : EReal)))
    (hf0_plus :
      ∀ y : Fin n → Real,
        (f0_plus y : EReal) =
          recessionIncrementSupOn Set.univ f y) :
    (∀ y : Fin n → Real, ∀ v : Real,
        ((∀ x : Fin n → Real, ∀ t : Real, f (x + t • y) = f x + t * v) ↔
            (let epi : Set (EuclideanSpace Real (Fin (n + 1))) :=
              euclideanEpigraph (fun x => (f x : EReal));
              let yv : EuclideanSpace Real (Fin (n + 1)) :=
                (appendAffineEquiv n 1)
                  ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm y,
                    (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm
                      (fun _ : Fin 1 => v));
              yv ∈ (-Set.rayRecessionCone ℝ epi) ∩ Set.rayRecessionCone ℝ epi)) ∧
          ((let epi : Set (EuclideanSpace Real (Fin (n + 1))) :=
              euclideanEpigraph (fun x => (f x : EReal));
              let yv : EuclideanSpace Real (Fin (n + 1)) :=
                (appendAffineEquiv n 1)
                  ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm y,
                    (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm
                      (fun _ : Fin 1 => v));
              yv ∈ (-Set.rayRecessionCone ℝ epi) ∩ Set.rayRecessionCone ℝ epi) ↔
            (-(f0_plus (-y)) = f0_plus y ∧ f0_plus y = v))) ∧
      (∀ y : Fin n → Real,
        ERealFunction.ClosedConvexFunction (fun x => (f x : EReal)) →
          (∃ x ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) (fun x => (f x : EReal)),
              ∃ a b : Real, ∀ t : Real, f (x + t • y) = a * t + b) →
          (∀ x : Fin n → Real, ∀ t : Real, f (x + t • y) = f x + t * f0_plus y) ∧
            (let epi : Set (EuclideanSpace Real (Fin (n + 1))) :=
              euclideanEpigraph (fun x => (f x : EReal));
              let yv : EuclideanSpace Real (Fin (n + 1)) :=
                (appendAffineEquiv n 1)
                  ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm y,
                    (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm
                      (fun _ : Fin 1 => f0_plus y));
              yv ∈ (-Set.rayRecessionCone ℝ epi) ∩ Set.rayRecessionCone ℝ epi) ∧
            (-(f0_plus (-y)) = f0_plus y)) := by
  classical
  let eN : (Fin n → Real) ≃ᵃ[Real] EuclideanSpace Real (Fin n) :=
    (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm.toLinearEquiv.toAffineEquiv
  let e1 : Real ≃ᵃ[Real] EuclideanSpace Real (Fin 1) :=
    ((ContinuousLinearEquiv.funUnique (ι := Fin 1) (R := Real) (M := Real)).symm.toLinearEquiv.trans
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm.toLinearEquiv).toAffineEquiv
  let g : (Fin n → Real) × Real ≃ᵃ[Real]
      (EuclideanSpace Real (Fin n) × EuclideanSpace Real (Fin 1)) :=
    AffineEquiv.prodCongr eN e1
  let epi : Set (EuclideanSpace Real (Fin (n + 1))) :=
    euclideanEpigraph (fun x => (f x : EReal))
  let yv : (Fin n → Real) → Real → EuclideanSpace Real (Fin (n + 1)) :=
    fun y v => (appendAffineEquiv n 1) (g (y, v))
  have hmem_iff :
      ∀ y v,
        yv y v ∈ Set.rayRecessionCone ℝ epi ↔
          ∀ x : Fin n → Real, ∀ t : Real, 0 ≤ t → f (x + t • y) ≤ f x + t * v := by
    intro y v
    exact mem_rayRecessionCone_euclideanEpigraph_iff (f := f) (y := y) (v := v)
  have hneg_yv : ∀ y v, yv (-y) (-v) = - yv y v := by
    intro y v
    exact embedded_epigraph_neg (n := n) y v
  have hineq_of_f0 :
      ∀ {y : Fin n → Real} {v : Real},
        f0_plus y = v →
          ∀ x : Fin n → Real, ∀ t : Real, 0 ≤ t → f (x + t • y) ≤ f x + t * v := by
    intro y v hyv x t ht
    by_cases ht0 : t = 0
    · subst ht0
      simp
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hbound :=
        (recessionFunction_le_iff_ray rfl hf hf0_plus y v).mp
          (EReal.coe_le_coe_iff.mpr hyv.le) x t htpos
      have hstep : f (x + t • y) - f x ≤ v * t := (div_le_iff₀ htpos).mp hbound
      linarith only [hstep, mul_comm v t]
  have hconst_to_f0 :
      ∀ {y : Fin n → Real} {v : Real},
        (∀ x : Fin n → Real, f (x + y) - f x = v) → f0_plus y = v := by
    intro y v hconst
    have hle : (f0_plus y : EReal) ≤ (v : EReal) :=
      (recessionFunction_le_iff hf0_plus y v).mpr (fun x _ => by rw [hconst x])
    have hge : (v : EReal) ≤ (f0_plus y : EReal) := by
      rw [hf0_plus y, recessionIncrementSupOn]
      exact le_sSup ⟨0, Set.mem_univ _, by rw [hconst 0]⟩
    exact le_antisymm (EReal.coe_le_coe_iff.mp hle) (EReal.coe_le_coe_iff.mp hge)
  have hmain :
      ∀ y v,
        ((∀ x : Fin n → Real, ∀ t : Real, f (x + t • y) = f x + t * v) ↔
            (yv y v ∈ (-Set.rayRecessionCone ℝ epi) ∩ Set.rayRecessionCone ℝ epi)) ∧
          ((yv y v ∈ (-Set.rayRecessionCone ℝ epi) ∩ Set.rayRecessionCone ℝ epi) ↔
            (-(f0_plus (-y)) = f0_plus y ∧ f0_plus y = v)) := by
    intro y v
    have hAB :
        (∀ x : Fin n → Real, ∀ t : Real, f (x + t • y) = f x + t * v) ↔
          yv y v ∈ (-Set.rayRecessionCone ℝ epi) ∩ Set.rayRecessionCone ℝ epi := by
      constructor
      · intro h
        have hineq :
            ∀ x : Fin n → Real, ∀ t : Real, 0 ≤ t →
              f (x + t • y) ≤ f x + t * v := by
          intro x t ht
          exact le_of_eq (h x t)
        have hypos : yv y v ∈ Set.rayRecessionCone ℝ epi := (hmem_iff y v).2 hineq
        have hineq_neg :
            ∀ x : Fin n → Real, ∀ t : Real, 0 ≤ t →
              f (x + t • (-y)) ≤ f x + t * (-v) := by
          intro x t ht
          have h' := h x (-t)
          have h'' : f (x + t • (-y)) = f x + t * (-v) := by
            simpa [smul_neg, neg_smul, mul_neg, neg_mul, add_comm, add_left_comm, add_assoc] using h'
          exact le_of_eq h''
        have hyneg' : yv (-y) (-v) ∈ Set.rayRecessionCone ℝ epi :=
          (hmem_iff (-y) (-v)).2 hineq_neg
        have hyneg : - yv y v ∈ Set.rayRecessionCone ℝ epi := by
          simpa [hneg_yv y v] using hyneg'
        have hyneg_mem : yv y v ∈ -Set.rayRecessionCone ℝ epi := by
          simpa [Set.mem_neg] using hyneg
        exact ⟨hyneg_mem, hypos⟩
      · intro h
        rcases h with ⟨hyneg_mem, hypos⟩
        have hpos_ineq :
            ∀ x : Fin n → Real, ∀ t : Real, 0 ≤ t →
              f (x + t • y) ≤ f x + t * v :=
          (hmem_iff y v).1 hypos
        have hyneg : - yv y v ∈ Set.rayRecessionCone ℝ epi := by
          simpa [Set.mem_neg] using hyneg_mem
        have hyneg' : yv (-y) (-v) ∈ Set.rayRecessionCone ℝ epi := by
          simpa [hneg_yv y v] using hyneg
        have hneg_ineq :
            ∀ x : Fin n → Real, ∀ t : Real, 0 ≤ t →
              f (x + t • (-y)) ≤ f x + t * (-v) :=
          (hmem_iff (-y) (-v)).1 hyneg'
        exact Function.ray_eq_of_two_sided_le (f := f) (y := y) (v := v) hpos_ineq hneg_ineq
    have hAC :
        (∀ x : Fin n → Real, ∀ t : Real, f (x + t • y) = f x + t * v) →
          (-(f0_plus (-y)) = f0_plus y ∧ f0_plus y = v) := by
      intro h
      have hconst : ∀ x : Fin n → Real, f (x + y) - f x = v := by
        intro x
        have h1 := h x 1
        have h1' : f (x + y) = f x + v := by
          simpa using h1
        calc
          f (x + y) - f x = (f x + v) - f x := by
            simp [h1']
          _ = v := by
            ring
      have hy : f0_plus y = v := hconst_to_f0 hconst
      have hconst_neg : ∀ x : Fin n → Real, f (x + (-y)) - f x = -v := by
        intro x
        have h1 := h x (-1)
        have h1' : f (x + (-y)) = f x + (-v) := by
          simpa [smul_neg, neg_smul, mul_neg, neg_mul, add_comm, add_left_comm, add_assoc] using h1
        calc
          f (x + (-y)) - f x = (f x + (-v)) - f x := by
            simp [h1']
          _ = -v := by
            ring
      have hyneg : f0_plus (-y) = -v := hconst_to_f0 hconst_neg
      refine ⟨?_, hy⟩
      simp [hyneg, hy]
    have hBC :
        (yv y v ∈ (-Set.rayRecessionCone ℝ epi) ∩ Set.rayRecessionCone ℝ epi) →
          (-(f0_plus (-y)) = f0_plus y ∧ f0_plus y = v) :=
      fun hb => hAC (hAB.mpr hb)
    have hCB :
        (-(f0_plus (-y)) = f0_plus y ∧ f0_plus y = v) →
          (yv y v ∈ (-Set.rayRecessionCone ℝ epi) ∩ Set.rayRecessionCone ℝ epi) := by
      intro hc
      have hfy : f0_plus y = v := hc.2
      have hfneg' : f0_plus (-y) = - f0_plus y := by
        have := congrArg Neg.neg hc.1
        simpa using this
      have hfneg : f0_plus (-y) = -v := by
        simpa [hfy] using hfneg'
      have hineq := hineq_of_f0 (y := y) (v := v) hfy
      have hineq_neg := hineq_of_f0 (y := -y) (v := -v) hfneg
      have hypos : yv y v ∈ Set.rayRecessionCone ℝ epi := (hmem_iff y v).2 hineq
      have hyneg' : yv (-y) (-v) ∈ Set.rayRecessionCone ℝ epi := (hmem_iff (-y) (-v)).2 hineq_neg
      have hyneg : - yv y v ∈ Set.rayRecessionCone ℝ epi := by
        simpa [hneg_yv y v] using hyneg'
      have hyneg_mem : yv y v ∈ -Set.rayRecessionCone ℝ epi := by
        simpa [Set.mem_neg] using hyneg
      exact ⟨hyneg_mem, hypos⟩
    exact ⟨hAB, ⟨hBC, hCB⟩⟩
  refine ⟨?_, ?_⟩
  · exact hmain
  · intro y hclosed h_affine
    rcases h_affine with ⟨x, hx, a, b, h_affine⟩
    have hfb :
        f0_plus y = a ∧ f0_plus (-y) = -a :=
      recession_eq_slope_of_affine_line (f := f) (f0_plus := f0_plus) hf0_plus hclosed
        (x := x) hx (y := y) (a := a) (b := b) h_affine
    have hy : f0_plus y = a := hfb.1
    have hyneg : f0_plus (-y) = -a := hfb.2
    have hc : (-(f0_plus (-y)) = f0_plus y ∧ f0_plus y = f0_plus y) := by
      refine ⟨?_, rfl⟩
      simp [hyneg, hy]
    have hmain_y := hmain y (f0_plus y)
    have hb : yv y (f0_plus y) ∈ (-Set.rayRecessionCone ℝ epi) ∩ Set.rayRecessionCone ℝ epi :=
      (hmain_y.2).mpr hc
    have ha : ∀ x : Fin n → Real, ∀ t : Real, f (x + t • y) = f x + t * f0_plus y :=
      (hmain_y.1).mpr hb
    refine ⟨ha, ?_, ?_⟩
    · exact hb
    · simp [hyneg, hy]

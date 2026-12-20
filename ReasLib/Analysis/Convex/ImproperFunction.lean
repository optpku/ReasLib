/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xinyi Guo, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.FunctionClosure
public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Improper convex functions

An improper convex function on a finite real coordinate space takes value
`−∞` throughout the relative interior of its effective domain. Lower
semicontinuity rules out finite values altogether. The convex closure
is closed and improper and agrees with the function on the relative
interior. For a dense effective domain, the real epigraphs of the function
and its convex closure have the same closure.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 7.
-/

public section

noncomputable section
open scoped Topology

/-- An improper convex function with nonempty effective domain attains `⊥` there. -/
private lemma improperConvexFunctionOn_exists_bot_of_effectiveDomain_nonempty {n : Nat}
    {f : (Fin n → Real) → EReal}
    (hf : ImproperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f)
    (hne : Set.Nonempty (effectiveDomain (Set.univ : Set (Fin n → Real)) f)) :
    ∃ u ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f, f u = (⊥ : EReal) := by
  rcases
      improperConvexFunctionOn_cases_epigraph_empty_or_bot
        (S := (Set.univ : Set (Fin n → Real))) (f := f) hf with
    hcase | hcase
  · have hne_epi :
        Set.Nonempty (epigraph (Set.univ : Set (Fin n → Real)) f) :=
      (nonempty_epigraph_iff_nonempty_effectiveDomain
            (S := (Set.univ : Set (Fin n → Real))) (f := f)).2 hne
    exact (hcase hne_epi).elim
  · rcases hcase with ⟨u, huS, hubot⟩
    have hu_dom :
        u ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f := by
      have hlt : f u < (⊤ : EReal) := by
        simp [hubot]
      have hu' :
          u ∈ {x | x ∈ (Set.univ : Set (Fin n → Real)) ∧ f x < (⊤ : EReal)} :=
        ⟨by simp [huS], hlt⟩
      simpa [effectiveDomain_eq] using hu'
    exact ⟨u, hu_dom, hubot⟩

/-- An affine combination with a nonzero parameter can be inverted along the same line
using the reciprocal parameter. -/
private lemma affine_combo_inverse {n : Nat} {u x y : EuclideanSpace Real (Fin n)} {μ : Real}
    (hμ : μ ≠ 0)
    (hy : y = (1 - μ) • u + μ • x) :
    x = (1 - μ⁻¹) • u + μ⁻¹ • y := by
  have hy' : y = AffineMap.lineMap u x μ := by
    simpa [AffineMap.lineMap_apply_module] using hy
  have hx' : AffineMap.lineMap u y μ⁻¹ = x := by
    simp [hy', hμ]
  calc
    x = AffineMap.lineMap u y μ⁻¹ := by simpa using hx'.symm
    _ = (1 - μ⁻¹) • u + μ⁻¹ • y := by
      simp [AffineMap.lineMap_apply_module]

/-- A strict convex combination has value `⊥` if one endpoint has value `⊥` and
the other has value below `⊤`. -/
private lemma convex_combo_eq_bot_of_bot_point {n : Nat} {f : (Fin n → Real) → EReal}
    (hconv : ConvexFunctionOn (Set.univ) f) {u y x : EuclideanSpace Real (Fin n)}
    (hu : f u = (⊥ : EReal)) (hy : f y < (⊤ : EReal)) {lam : Real}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hx : x = (1 - lam) • u + lam • y) :
    f x = (⊥ : EReal) := by
  refine (EReal.eq_bot_iff_forall_lt (x := f x)).2 ?_
  intro r
  rcases EReal.exists_between_coe_real hy with ⟨β, hfyβ, -⟩
  let α : Real := (r - lam * β) / (1 - lam)
  have hfuα : f u < (α : EReal) := by
    simp [hu]
  have hstrict :=
    (convexFunctionOn_univ_iff_strict_inequality (f := f)).1 hconv u y α β lam
      hfuα hfyβ hlam0 hlam1
  have hcoeff_real : (1 - lam) * α + lam * β = r := by
    have hne : (1 - lam) ≠ 0 := by linarith
    calc
      (1 - lam) * α + lam * β =
          (1 - lam) * ((r - lam * β) / (1 - lam)) + lam * β := by rfl
      _ = (r - lam * β) + lam * β := by
        field_simp [hne]
      _ = r := by ring
  have hcoeff :
      ((1 - lam : Real) : EReal) * (α : EReal) +
          ((lam : Real) : EReal) * (β : EReal) = (r : EReal) := by
    calc
      ((1 - lam : Real) : EReal) * (α : EReal) +
            ((lam : Real) : EReal) * (β : EReal) =
          (((1 - lam) * α + lam * β : Real) : EReal) := by
        simp [EReal.coe_mul, EReal.coe_add, add_comm]
      _ = (r : EReal) := by simp [hcoeff_real]
  have hstrict' :
      f x <
        ((1 - lam : Real) : EReal) * (α : EReal) + ((lam : Real) : EReal) * (β : EReal) := by
    simpa [hx] using hstrict
  exact lt_of_lt_of_eq hstrict' hcoeff

/-- An improper convex function is `⊥` throughout the relative interior of its effective
domain. Finite values can occur only at relative boundary points of that domain. -/
theorem improperConvexFunctionOn_eq_bot_on_ri_effectiveDomain {n : Nat}
    {f : (Fin n → Real) → EReal}
    (hf : ImproperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) :
    ∀ x ∈
      euclideanRelativeInterior n
        ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → Real)) f),
      f x = (⊥ : EReal) := by
  intro x hxri
  set C :
      Set (EuclideanSpace Real (Fin n)) :=
    (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
      effectiveDomain (Set.univ : Set (Fin n → Real)) f
  have hxC : x ∈ C := (euclideanRelativeInterior_subset_closure n C).1 hxri
  have hne_dom : Set.Nonempty (effectiveDomain (Set.univ : Set (Fin n → Real)) f) := by
    refine ⟨(x : Fin n → Real), ?_⟩
    simpa [C] using hxC
  rcases
      improperConvexFunctionOn_exists_bot_of_effectiveDomain_nonempty
        (f := f) hf hne_dom with
    ⟨u0, hu0_dom, hu0_bot⟩
  let u : EuclideanSpace Real (Fin n) :=
    (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm u0
  have huC : u ∈ C := by
    have hu' : (u : Fin n → Real) ∈
        effectiveDomain (Set.univ : Set (Fin n → Real)) f := by
      simpa [u] using hu0_dom
    simpa [C] using hu'
  have hu_bot : f u = (⊥ : EReal) := by
    simpa [u] using hu0_bot
  have hCconv : Convex Real C := by
    have hconv_dom :
        Convex Real (effectiveDomain (Set.univ : Set (Fin n → Real)) f) :=
      effectiveDomain_convex (S := (Set.univ : Set (Fin n → Real))) (f := f) hf.1
    exact (Convex.linear_preimage (s := effectiveDomain (Set.univ : Set (Fin n → Real)) f)
        hconv_dom (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).toLinearMap)
  have hCne : C.Nonempty := ⟨x, hxC⟩
  have h_ext :=
    (euclideanRelativeInterior_iff_forall_exists_affine_combination_mem n C hCconv hCne
          x).1 hxri
  rcases h_ext u huC with ⟨μ, hμ1, hyC⟩
  set y : EuclideanSpace Real (Fin n) := (1 - μ) • u + μ • x
  have hy_dom : (y : Fin n → Real) ∈
      effectiveDomain (Set.univ : Set (Fin n → Real)) f := by
    have hyC' : y ∈ C := by
      simpa [y] using hyC
    simpa [C] using hyC'
  have hy_lt_top : f y < (⊤ : EReal) := by
    have hy' :
        (y : Fin n → Real) ∈
          {x | x ∈ (Set.univ : Set (Fin n → Real)) ∧ f x < (⊤ : EReal)} := by
      simpa [effectiveDomain_eq] using hy_dom
    simpa using hy'.2
  have hμpos : 0 < μ := by linarith
  have hμne : μ ≠ 0 := ne_of_gt hμpos
  have hx_eq : x = (1 - μ⁻¹) • u + μ⁻¹ • y := by
    have hy_def : y = (1 - μ) • u + μ • x := by rfl
    exact affine_combo_inverse (u := u) (x := x) (y := y) hμne hy_def
  have hmuinv0 : 0 < μ⁻¹ := inv_pos.mpr hμpos
  have hmuinv1 : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ1
  exact
    convex_combo_eq_bot_of_bot_point (f := f) hf.1 (u := u) (y := y) (x := x) hu_bot
      hy_lt_top hmuinv0 hmuinv1 hx_eq

/-- If a convex function has a bottom value, then it attains `⊥` on `ri (dom f)`. -/
lemma exists_bot_on_ri_effectiveDomain_of_exists_bot {n : Nat}
    {f : (Fin n → Real) → EReal} (hf : ConvexFunction f)
    (hbot : ∃ x, f x = (⊥ : EReal)) :
    ∃ y ∈
      euclideanRelativeInterior n
        ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → Real)) f),
      f (y : Fin n → Real) = (⊥ : EReal) := by
  classical
  have hf_improper :
      ImproperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f := by
    refine ⟨?_, ?_⟩
    · simpa [ConvexFunction] using hf
    · intro hproper
      rcases hproper with ⟨_, _, hnotbot⟩
      rcases hbot with ⟨x0, hx0⟩
      exact (hnotbot x0 (by simp) hx0)
  set C :
      Set (EuclideanSpace Real (Fin n)) :=
    (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
      effectiveDomain (Set.univ : Set (Fin n → Real)) f with hC
  have hconv_dom :
      Convex Real (effectiveDomain (Set.univ : Set (Fin n → Real)) f) :=
    effectiveDomain_convex (S := (Set.univ : Set (Fin n → Real))) (f := f)
      (by simpa [ConvexFunction] using hf)
  have hCconv : Convex Real C := by
    simpa [hC] using!
      (Convex.linear_preimage
        (s := effectiveDomain (Set.univ : Set (Fin n → Real)) f)
        hconv_dom
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).toLinearMap)
  rcases hbot with ⟨x0, hx0⟩
  have hx0_ne_top : f x0 ≠ (⊤ : EReal) := by
    simp [hx0]
  have hx0_lt_top : f x0 < (⊤ : EReal) :=
    (lt_top_iff_ne_top).2 hx0_ne_top
  have hx0_eff :
      x0 ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f := by
    have hx0_mem :
        x0 ∈ {x | x ∈ (Set.univ : Set (Fin n → Real)) ∧ f x < (⊤ : EReal)} := by
      exact ⟨by simp, hx0_lt_top⟩
    simpa [effectiveDomain_eq] using hx0_mem
  have hCne : C.Nonempty := by
    refine ⟨(EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm x0, ?_⟩
    simpa [hC] using hx0_eff
  have hri_ne :
      (euclideanRelativeInterior n C).Nonempty :=
    (euclideanRelativeInterior_closure_convex_affineSpan n C hCconv).2.2.2.2 hCne
  rcases hri_ne with ⟨y, hyri⟩
  have hbot_ri :=
    improperConvexFunctionOn_eq_bot_on_ri_effectiveDomain (f := f) hf_improper
  have hybot : f y = (⊥ : EReal) := hbot_ri y (by simpa [hC] using hyri)
  exact ⟨y, by simpa [hC] using hyri, hybot⟩

/-- Lower semicontinuity extends `f = ⊥` from `ri (dom f)` to its closure. -/
private lemma improperConvexFunctionOn_eq_bot_on_closure_ri_effectiveDomain {n : Nat}
    {f : (Fin n → Real) → EReal}
    (hls : LowerSemicontinuous f)
    (hf : ImproperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) :
    ∀ x ∈
      closure
        (euclideanRelativeInterior n
          ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → Real)) f)),
      f x = (⊥ : EReal) := by
  intro x hx
  set C :
      Set (EuclideanSpace Real (Fin n)) :=
    (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
      effectiveDomain (Set.univ : Set (Fin n → Real)) f
  set D : Set (EuclideanSpace Real (Fin n)) :=
    (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
      {x | f x ≤ (⊥ : EReal)}
  have hclosed : IsClosed D := by
    have hclosed' : IsClosed {x | f x ≤ (⊥ : EReal)} :=
      hls.isClosed_preimage (⊥ : EReal)
    have hcont :
        Continuous (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) := by
      exact (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).continuous
    simpa [D] using hclosed'.preimage hcont
  have hsubset : euclideanRelativeInterior n C ⊆ D := by
    intro y hy
    have hybot :=
      improperConvexFunctionOn_eq_bot_on_ri_effectiveDomain (f := f) hf y hy
    simp [D, hybot]
  have hxmem : x ∈ D := (closure_minimal hsubset hclosed) (by simpa [C] using hx)
  have hx_le : f x ≤ (⊥ : EReal) := by
    simpa [D] using hxmem
  exact le_antisymm hx_le bot_le

/-- Points of the effective domain lie in the closure of its relative interior. -/
private lemma mem_closure_ri_effectiveDomain_of_mem {n : Nat}
    {f : (Fin n → Real) → EReal}
    (hf : ImproperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f)
    {x : Fin n → Real}
    (hx : x ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f) :
    ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm x) ∈
      closure
        (euclideanRelativeInterior n
          ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → Real)) f)) := by
  set C :
      Set (EuclideanSpace Real (Fin n)) :=
    (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
      effectiveDomain (Set.univ : Set (Fin n → Real)) f
  set x' : EuclideanSpace Real (Fin n) :=
    (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm x
  have hCconv : Convex Real C := by
    have hconv_dom :
        Convex Real (effectiveDomain (Set.univ : Set (Fin n → Real)) f) :=
      effectiveDomain_convex (S := (Set.univ : Set (Fin n → Real))) (f := f) hf.1
    exact (Convex.linear_preimage (s := effectiveDomain (Set.univ : Set (Fin n → Real)) f)
        hconv_dom (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).toLinearMap)
  have hcl_eq :
      closure (euclideanRelativeInterior n C) = closure C :=
    (euclidean_closure_relativeInterior_eq_and_relativeInterior_closure_eq n C hCconv).1
  have hxC : x' ∈ C := by
    simpa [C, x'] using hx
  have hx_closure : x' ∈ closure C :=
    subset_closure hxC
  simpa [C, hcl_eq, x'] using hx_closure

/-- A lower semicontinuous improper convex function takes only the values `⊤` and `⊥`. -/
theorem lowerSemicontinuous_improperConvexFunction_no_finite_values {n : Nat}
    {f : (Fin n → Real) → EReal}
    (hf : ImproperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f)
    (hls : LowerSemicontinuous f) :
    ∀ x, f x = (⊤ : EReal) ∨ f x = (⊥ : EReal) := by
  show ∀ x, f x = (⊤ : EReal) ∨ f x = (⊥ : EReal)
  intro x
  by_cases htop : f x = (⊤ : EReal)
  · exact Or.inl htop
  · have hx_lt_top : f x < (⊤ : EReal) := by
      exact (lt_top_iff_ne_top).2 htop
    have hx_dom : x ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f := by
      have hx' :
          x ∈ {x | x ∈ (Set.univ : Set (Fin n → Real)) ∧ f x < (⊤ : EReal)} :=
        ⟨by simp, hx_lt_top⟩
      simpa [effectiveDomain_eq] using hx'
    set x' : EuclideanSpace Real (Fin n) :=
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm x
    have hx_closure :
        x' ∈
          closure
            (euclideanRelativeInterior n
              ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
                effectiveDomain (Set.univ : Set (Fin n → Real)) f)) :=
      by
        simpa [x'] using
          (mem_closure_ri_effectiveDomain_of_mem (f := f) hf hx_dom)
    have hx_bot :
        f x = (⊥ : EReal) := by
      simpa [x'] using
        (improperConvexFunctionOn_eq_bot_on_closure_ri_effectiveDomain
            (f := f) hls hf x' hx_closure)
    exact Or.inr hx_bot

/-- The convex closure of an improper convex function is closed and improper, and agrees
with the function on the relative interior of its effective domain. -/
theorem convexFunctionClosure_closed_improperConvexFunctionOn_and_agrees_on_ri
    {n : Nat} {f : (Fin n → Real) → EReal}
    (hf : ImproperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) :
    (ERealFunction.ClosedConvexFunction (convexFunctionClosure f) ∧
        ImproperConvexFunctionOn (Set.univ : Set (Fin n → Real))
          (convexFunctionClosure f)) ∧
      ∀ x ∈
        euclideanRelativeInterior n
          ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → Real)) f),
        convexFunctionClosure f x = f x := by
  classical
  by_cases hbot : ∃ x, f x = (⊥ : EReal)
  · have hcl : convexFunctionClosure f = (fun _ => (⊥ : EReal)) :=
      convexFunctionClosure_eq_bot_of_exists_bot (f := f) hbot
    have hclosed_improper :
        ERealFunction.ClosedConvexFunction (convexFunctionClosure f) ∧
          ImproperConvexFunctionOn (Set.univ : Set (Fin n → Real))
            (convexFunctionClosure f) := by
      simpa [hcl] using (closed_improper_const_bot (n := n))
    refine ⟨hclosed_improper, ?_⟩
    intro x hx
    have hx_bot :
        f x = (⊥ : EReal) :=
      improperConvexFunctionOn_eq_bot_on_ri_effectiveDomain (f := f) hf x hx
    simp [hcl, hx_bot]
  · have hcase :=
      improperConvexFunctionOn_cases_epigraph_empty_or_bot
        (S := (Set.univ : Set (Fin n → Real))) (f := f) hf
    have hne : ¬ Set.Nonempty (epigraph (Set.univ : Set (Fin n → Real)) f) := by
      rcases hcase with hcase | hcase
      · exact hcase
      · rcases hcase with ⟨x, -, hxbot⟩
        exact (hbot ⟨x, hxbot⟩).elim
    have htop : f = (fun _ => (⊤ : EReal)) := by
      funext x
      have hx : x ∈ (Set.univ : Set (Fin n → Real)) := by simp
      exact
        epigraph_empty_imp_forall_top (S := (Set.univ : Set (Fin n → Real))) (f := f)
          hne x hx
    have hcl :
        convexFunctionClosure f = (fun _ => (⊤ : EReal)) := by
      simpa [htop] using (convexFunctionClosure_const_top (n := n))
    have hclosed_improper :
        ERealFunction.ClosedConvexFunction (convexFunctionClosure f) ∧
          ImproperConvexFunctionOn (Set.univ : Set (Fin n → Real))
            (convexFunctionClosure f) := by
      simpa [hcl] using (closed_improper_const_top (n := n))
    refine ⟨hclosed_improper, ?_⟩
    intro x hx
    have hx_top : convexFunctionClosure f x = (⊤ : EReal) := by
      simp [hcl]
    simpa [htop] using hx_top

/-- Relative openness of the effective domain forces `⊥` on it for improper functions. -/
private lemma improperConvexFunctionOn_eq_bot_on_effectiveDomain_of_relOpen {n : Nat}
    {f : (Fin n → Real) → EReal}
    (hf : ImproperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f)
    (hopen : euclideanRelativelyOpen n
      ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
        effectiveDomain (Set.univ : Set (Fin n → Real)) f)) :
    ∀ x ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f, f x = (⊥ : EReal) := by
  intro x hx
  set x' : EuclideanSpace Real (Fin n) :=
    (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm x
  have hxC :
      x' ∈
        (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → Real)) f := by
    simpa [x'] using hx
  have hopen' :
      euclideanRelativeInterior n
          ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → Real)) f) =
        (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → Real)) f := by
    simpa [euclideanRelativelyOpen] using hopen
  have hxri :
      x' ∈
        euclideanRelativeInterior n
          ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → Real)) f) := by
    simpa [hopen'] using hxC
  have hxbot :=
    improperConvexFunctionOn_eq_bot_on_ri_effectiveDomain (f := f) hf x' hxri
  simpa [x'] using hxbot

/-- A convex function with relatively open effective domain either stays strictly above
`⊥` everywhere or takes only infinite values. This applies in particular when its
effective domain is the whole space. -/
theorem convexFunction_relativelyOpen_effectiveDomain_or_infinite {n : Nat}
    {f : (Fin n → Real) → EReal}
    (hf : ConvexFunction f)
    (hopen : euclideanRelativelyOpen n
      ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
        effectiveDomain (Set.univ : Set (Fin n → Real)) f)) :
    (∀ x, (⊥ : EReal) < f x) ∨ (∀ x, f x = (⊤ : EReal) ∨ f x = (⊥ : EReal)) := by
  by_cases hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f
  · left
    exact properConvexFunctionOn_univ_imp_bot_lt (f := f) hproper
  · right
    have hconv_on : ConvexFunctionOn (Set.univ : Set (Fin n → Real)) f := by
      simpa [ConvexFunction] using hf
    have himproper :
        ImproperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f := by
      exact ⟨hconv_on, hproper⟩
    intro x
    by_cases hx : x ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f
    · have hxbot :
          f x = (⊥ : EReal) :=
        improperConvexFunctionOn_eq_bot_on_effectiveDomain_of_relOpen
          (f := f) himproper hopen x hx
      exact Or.inr hxbot
    · have hxtop :
          f x = (⊤ : EReal) :=
        not_mem_effectiveDomain_univ_imp_eq_top (f := f) hx
      exact Or.inl hxtop

/-- The closure of an improper convex function agrees with the function on `ri (dom f)`. -/
lemma convexFunctionClosure_agrees_on_ri_of_improper {n : Nat}
    {f : (Fin n → Real) → EReal}
    (hf : ImproperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) :
    ∀ x ∈
      euclideanRelativeInterior n
        ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → Real)) f),
      convexFunctionClosure f x = f x := by
  exact
    (convexFunctionClosure_closed_improperConvexFunctionOn_and_agrees_on_ri
        (f := f) hf).2

/-- The epigraph of the constant `⊥` function is all of `ℝ^n × ℝ`. -/
private lemma epigraph_const_bot_univ {n : Nat} :
    epigraph (S := (Set.univ : Set (Fin n → Real))) (fun _ => (⊥ : EReal)) =
      (Set.univ : Set ((Fin n → Real) × Real)) := by
  ext p
  constructor
  · intro hp
    exact Set.mem_univ p
  · intro hp
    exact ⟨Set.mem_univ p.1, bot_le⟩

/-- An improper convex function that attains `⊥` and has dense effective domain
has dense real-height epigraph. -/
lemma closure_epigraph_univ_of_exists_bot {n : Nat} {f : (Fin n → Real) → EReal}
    (hf : ImproperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f)
    (_hbot : ∃ x, f x = (⊥ : EReal))
    (hdense : closure (effectiveDomain (Set.univ : Set (Fin n → Real)) f) = Set.univ) :
    closure (epigraph (S := (Set.univ : Set (Fin n → Real))) f) =
      (Set.univ : Set ((Fin n → Real) × Real)) := by
  classical
  set C :
      Set (EuclideanSpace Real (Fin n)) :=
    (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
      effectiveDomain (Set.univ : Set (Fin n → Real)) f
  have hCconv : Convex Real C := by
    have hconv_dom :
        Convex Real (effectiveDomain (Set.univ : Set (Fin n → Real)) f) :=
      effectiveDomain_convex (S := (Set.univ : Set (Fin n → Real))) (f := f) hf.1
    exact (Convex.linear_preimage
        (s := effectiveDomain (Set.univ : Set (Fin n → Real)) f)
        hconv_dom
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).toLinearMap)
  have hcl_C : closure C = Set.univ := by
    have hpre :
        closure C =
          (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
            closure (effectiveDomain (Set.univ : Set (Fin n → Real)) f) := by
      exact (Homeomorph.preimage_closure
            (h := (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).toHomeomorph)
            (s := effectiveDomain (Set.univ : Set (Fin n → Real)) f)).symm
    calc
      closure C =
          (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
            closure (effectiveDomain (Set.univ : Set (Fin n → Real)) f) := hpre
      _ =
          (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
            (Set.univ : Set (Fin n → Real)) := by
          simp [hdense]
      _ = (Set.univ : Set (EuclideanSpace Real (Fin n))) := by
        simp
  have hcl_ri :
      closure (euclideanRelativeInterior n C) =
        (Set.univ : Set (EuclideanSpace Real (Fin n))) := by
    have hcl_ri_C :=
      (euclidean_closure_relativeInterior_eq_and_relativeInterior_closure_eq n C hCconv).1
    simpa [hcl_C] using hcl_ri_C
  set A : Set (Fin n → Real) :=
    (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ''
      (euclideanRelativeInterior n C)
  have hA_dense : Dense A := by
    have hdenseRange :
        DenseRange (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) := by
      intro y
      refine subset_closure ?_
      refine ⟨(EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm y, ?_⟩
      simp
    have hcont :
        Continuous (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) := by
      exact (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).continuous
    have hri_dense : Dense (euclideanRelativeInterior n C) := by
      intro x
      simp [hcl_ri]
    simpa [A] using
      (DenseRange.dense_image
        (f := fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real))
        hdenseRange hcont hri_dense)
  have hprod_dense :
      Dense (A ×ˢ (Set.univ : Set Real)) := by
    have h_univ_dense : Dense (Set.univ : Set Real) := by
      intro x
      simp
    exact Dense.prod hA_dense h_univ_dense
  have hsubset :
      A ×ˢ (Set.univ : Set Real) ⊆
        epigraph (S := (Set.univ : Set (Fin n → Real))) f := by
    intro p hp
    rcases hp with ⟨hx, -⟩
    rcases hx with ⟨y, hy, hyEq⟩
    have hybot : f y = (⊥ : EReal) :=
      improperConvexFunctionOn_eq_bot_on_ri_effectiveDomain (f := f) hf y hy
    have hybot' : f p.1 = (⊥ : EReal) := by
      simpa [hyEq] using hybot
    refine (mem_epigraph_univ_iff (f := f)).2 ?_
    simp [hybot']
  have hdense_epi :
      Dense (epigraph (S := (Set.univ : Set (Fin n → Real))) f) :=
    Dense.mono hsubset hprod_dense
  ext p
  constructor
  · intro hp
    exact Set.mem_univ p
  · intro hp
    exact hdense_epi p

/-- An improper convex function with dense effective domain agrees with its convex
closure on the relative interior of the domain, and their real-height epigraphs have
the same closure. -/
theorem convexFunctionClosure_agrees_on_ri_and_same_epigraph_closure {n : Nat}
    {f : (Fin n → Real) → EReal}
    (hf : ImproperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f)
    (hdense : closure (effectiveDomain (Set.univ : Set (Fin n → Real)) f) = Set.univ) :
    (∀ x ∈
        euclideanRelativeInterior n
          ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → Real)) f),
        convexFunctionClosure f x = f x) ∧
      closure (epigraph (S := (Set.univ : Set (Fin n → Real)))
        (convexFunctionClosure f)) =
        closure (epigraph (S := (Set.univ : Set (Fin n → Real))) f) := by
  classical
  have hri :
      ∀ x ∈
        euclideanRelativeInterior n
          ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → Real)) f),
        convexFunctionClosure f x = f x :=
    convexFunctionClosure_agrees_on_ri_of_improper (f := f) hf
  by_cases hbot : ∃ x, f x = (⊥ : EReal)
  · have hcl :
        convexFunctionClosure f = (fun _ => (⊥ : EReal)) :=
      convexFunctionClosure_eq_bot_of_exists_bot (f := f) hbot
    have hleft :
        closure (epigraph (S := (Set.univ : Set (Fin n → Real)))
          (convexFunctionClosure f)) =
          (Set.univ : Set ((Fin n → Real) × Real)) := by
      simp [hcl, epigraph_const_bot_univ]
    have hright :
        closure (epigraph (S := (Set.univ : Set (Fin n → Real))) f) =
          (Set.univ : Set ((Fin n → Real) × Real)) :=
      closure_epigraph_univ_of_exists_bot (f := f) hf hbot hdense
    have hclosure :
        closure (epigraph (S := (Set.univ : Set (Fin n → Real)))
          (convexFunctionClosure f)) =
          closure (epigraph (S := (Set.univ : Set (Fin n → Real))) f) := by
      calc
        closure (epigraph (S := (Set.univ : Set (Fin n → Real)))
            (convexFunctionClosure f)) =
            (Set.univ : Set ((Fin n → Real) × Real)) := hleft
        _ = closure (epigraph (S := (Set.univ : Set (Fin n → Real))) f) := by
          simp [hright]
    exact ⟨hri, hclosure⟩
  · have hbot' : ∀ x, f x ≠ (⊥ : EReal) := by
      intro x hx
      exact hbot ⟨x, hx⟩
    have h_epi :
        epigraph (S := (Set.univ : Set (Fin n → Real))) (convexFunctionClosure f) =
          closure (epigraph (S := (Set.univ : Set (Fin n → Real))) f) :=
      (epigraph_convexFunctionClosure_eq_closure_epigraph (f := f) hbot').1
    have hclosure :
        closure (epigraph (S := (Set.univ : Set (Fin n → Real)))
          (convexFunctionClosure f)) =
          closure (epigraph (S := (Set.univ : Set (Fin n → Real))) f) := by
      simp [h_epi]
    exact ⟨hri, hclosure⟩

/-- An improper convex function is `-∞` at every intrinsic-relative-interior point of its
effective domain, in `Fin` coordinates. -/
lemma improperConvexFunctionOn_eq_bot_on_intrinsicInterior_fin
    {m : Nat} {f : (Fin m → ℝ) → EReal}
    (himproper : ImproperConvexFunctionOn (Set.univ : Set (Fin m → ℝ)) f)
    {u : Fin m → ℝ}
    (hu : u ∈ intrinsicInterior ℝ
      (effectiveDomain (Set.univ : Set (Fin m → ℝ)) f)) :
    f u = (⊥ : EReal) := by
  have huFin :
      u ∈ euclideanRelativeInterior_fin m
        (effectiveDomain (Set.univ : Set (Fin m → ℝ)) f) := by
    rw [euclideanRelativeInterior_fin_eq_intrinsicInterior]
    exact hu
  let e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] (Fin m → ℝ) :=
    EuclideanSpace.equiv (ι := Fin m) (𝕜 := ℝ)
  have hPreimage :
      ((fun x : EuclideanSpace ℝ (Fin m) => (x : Fin m → ℝ)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin m → ℝ)) f) =
        e.symm '' effectiveDomain (Set.univ : Set (Fin m → ℝ)) f := by
    ext y
    constructor
    · intro hy
      exact ⟨e y, hy, by simp [e]⟩
    · rintro ⟨x, hx, rfl⟩
      simpa [e] using hx
  have huE :
      e.symm u ∈ euclideanRelativeInterior m
        ((fun x : EuclideanSpace ℝ (Fin m) => (x : Fin m → ℝ)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin m → ℝ)) f) := by
    have huImage :=
      (mem_euclideanRelativeInterior_fin_iff
        (n := m) (C := effectiveDomain (Set.univ : Set (Fin m → ℝ)) f)
        (x := u)).1 huFin
    simpa [e, hPreimage] using huImage
  simpa [e] using
    improperConvexFunctionOn_eq_bot_on_ri_effectiveDomain
      (f := f) himproper (e.symm u) huE

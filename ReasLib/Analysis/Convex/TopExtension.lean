/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.ProperFunctionOn
public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
import ReasLib.Data.EReal.RealBounds

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Guangxuan Pan, Siyuan Shao, Zaiwen Wen
-/

/-!
# Extension by positive infinity

Extending a real function by positive infinity outside a set makes that set
its effective domain. For a convex function finite on a nonempty convex
domain, this extension is proper and convex. The lemmas also track effective
domains under restriction to relative interiors and transport between
Euclidean space and coordinate functions.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 12.
-/

public section

noncomputable section

/-- A real-valued coordinate function extended by top off `S` has effective domain `S`. -/
lemma effectiveDomain_univ_if_top {n : ℕ} (S : Set (Fin n → Real))
    (f : (Fin n → Real) → Real) :
    effectiveDomain Set.univ (fun x => by
      classical
      exact if x ∈ S then (f x : EReal) else (⊤ : EReal)) = S := by
  classical
  rw [effectiveDomain_eq]
  ext x
  by_cases hx : x ∈ S <;> simp [hx, EReal.coe_lt_top]

/-- Extending a finite convex function by `⊤` outside a nonempty set yields a proper convex function
on `Set.univ`. -/
lemma properConvexFunctionOn_univ_if_top_comp_symm {n : ℕ}
    {riCE : Set (EuclideanSpace Real (Fin n))} (hri : riCE.Nonempty)
    (f : EuclideanSpace Real (Fin n) → Real) (hfconv : ConvexOn ℝ riCE f)
    (e : EuclideanSpace Real (Fin n) ≃L[Real] (Fin n → Real) :=
      EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) :
    ProperConvexFunctionOn (Set.univ : Set (Fin n → Real))
      (fun x : Fin n → Real => by
        classical
        exact if e.symm x ∈ riCE then (f (e.symm x) : EReal) else (⊤ : EReal)) := by
  classical
  let F : (Fin n → Real) → EReal :=
    fun x => if e.symm x ∈ riCE then (f (e.symm x) : EReal) else (⊤ : EReal)
  have hconvF : ConvexFunctionOn (Set.univ : Set (Fin n → Real)) F := by
    have hconv_g :
        ConvexOn ℝ {x : Fin n → Real | e.symm x ∈ riCE} (fun x => f (e.symm x)) := by
      exact hfconv.comp_linearMap e.symm.toLinearMap
    exact convexFunctionOn_univ_if_top hconv_g
  refine ⟨hconvF, ?_, ?_⟩
  · rcases hri with ⟨x0, hx0⟩
    refine ⟨(e x0, f x0), ?_⟩
    have : F (e x0) ≤ ((f x0) : EReal) := by
      simp [F, hx0]
    exact (mem_epigraph_univ_iff (f := F)).2 this
  · intro x _
    by_cases hx : e.symm x ∈ riCE
    · simp [hx]
    · simp [hx]

/-- For the `⊤`-extension `F` outside the relative interior `riCE`, the effective domain of `F`
pulled back to `EuclideanSpace` is exactly `riCE`; hence its relative interior is `riCE`. -/
lemma preimage_effectiveDomain_if_top_relativeInterior {n : ℕ} {C : Set (Fin n → Real)}
    (f : EuclideanSpace Real (Fin n) → Real) :
    let CE : Set (EuclideanSpace Real (Fin n)) :=
      (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹' C
    let riCE : Set (EuclideanSpace Real (Fin n)) := euclideanRelativeInterior n CE
    let e : EuclideanSpace Real (Fin n) ≃L[Real] (Fin n → Real) :=
      EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)
    let F : (Fin n → Real) → EReal :=
      fun x : Fin n → Real => by
        classical
        exact if e.symm x ∈ riCE then (f (e.symm x) : EReal) else (⊤ : EReal)
    ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
        effectiveDomain (Set.univ : Set (Fin n → Real)) F = riCE) ∧
      euclideanRelativeInterior n
          ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → Real)) F) = riCE := by
  classical
  intro CE riCE e F
  have hFdom : effectiveDomain Set.univ F = {x | e.symm x ∈ riCE} :=
    effectiveDomain_univ_if_top {x | e.symm x ∈ riCE} (fun x => f (e.symm x))
  have hdom :
      ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → Real)) F) = riCE := by
    rw [hFdom]
    ext z
    have hz_eq : (z : Fin n → Real) = e z := by
      simp [e, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv]
    change e.symm (z : Fin n → Real) ∈ riCE ↔ z ∈ riCE
    rw [hz_eq, e.symm_apply_apply]
  refine ⟨hdom, ?_⟩
  -- `ri (riCE) = riCE` since `riCE` is itself a relative interior.
  have hri_idem :
      euclideanRelativeInterior n (euclideanRelativeInterior n CE) =
        euclideanRelativeInterior n CE :=
    (euclidean_closure_closure_eq_and_relativeInterior_relativeInterior_eq n CE).2
  simpa [hdom, riCE] using hri_idem

/-- The effective domain of `x ↦ if x ∈ ri(dom f) then f x else ⊤` is exactly `ri(dom f)`. -/
lemma effectiveDomain_if_eq_intrinsicInterior (n : Nat) (f : (Fin n → Real) → EReal) :
    let C := effectiveDomain (Set.univ : Set (Fin n → Real)) f
    let A := intrinsicInterior ℝ C
    let g : (Fin n → Real) → EReal := fun x => by
      classical
      exact if x ∈ A then f x else ⊤
    effectiveDomain (Set.univ : Set (Fin n → Real)) g = A := by
  classical
  intro C A g
  ext x
  constructor
  · intro hx
    have hxlt : g x < (⊤ : EReal) := by
      have : x ∈ (Set.univ : Set (Fin n → Real)) ∧ g x < (⊤ : EReal) := by
        simpa [effectiveDomain_eq] using (show x ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) g from hx)
      exact this.2
    by_contra hxA
    -- If `x ∉ A`, then `g x = ⊤`, contradicting `g x < ⊤`.
    simp [g, hxA] at hxlt
  · intro hxA
    -- If `x ∈ A`, then `x ∈ dom f`, hence `f x < ⊤` and so `g x < ⊤`.
    have hxC : x ∈ C := intrinsicInterior_subset (𝕜 := ℝ) (s := C) hxA
    have hxlt_f : f x < (⊤ : EReal) := by
      have : x ∈ (Set.univ : Set (Fin n → Real)) ∧ f x < (⊤ : EReal) := by
        simpa [effectiveDomain_eq] using (show x ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f from hxC)
      exact this.2
    have hxlt_g : g x < (⊤ : EReal) := by
      simpa [g, hxA] using hxlt_f
    -- Use the characterization `dom g = {x | g x < ⊤}` (on `Set.univ`).
    have : x ∈ (Set.univ : Set (Fin n → Real)) ∧ g x < (⊤ : EReal) := ⟨by simp, hxlt_g⟩
    simpa [effectiveDomain_eq] using this

/-- Extending a convex function by `⊤` outside a convex set preserves convexity. -/
lemma convexFunction_if_eq_top_on_compl (n : Nat) (f : (Fin n → Real) → EReal) (hf : ConvexFunction f)
    (A : Set (Fin n → Real)) (hA : Convex ℝ A) :
    ConvexFunction (fun x : Fin n → Real => by
      classical
      exact if x ∈ A then f x else ⊤) := by
  classical
  let g : (Fin n → Real) → EReal := fun x => if x ∈ A then f x else ⊤
  change ConvexFunction g
  -- Compare epigraphs: outside `A` the inequality `⊤ ≤ μ` is impossible for real `μ`.
  unfold ConvexFunction ConvexFunctionOn at hf ⊢
  have hep :
      epigraph (Set.univ : Set (Fin n → Real)) g = epigraph A f := by
    ext p
    by_cases hp : p.1 ∈ A
    · constructor
      · intro hpE
        refine ⟨hp, ?_⟩
        simpa [epigraph, g, hp] using hpE.2
      · intro hpE
        refine ⟨Set.mem_univ p.1, ?_⟩
        simpa [epigraph, g, hp] using hpE.2
    · constructor
      · intro hpE
        have : (⊤ : EReal) ≤ (p.2 : EReal) := by
          simpa [epigraph, g, hp] using hpE.2
        exact (not_top_le_coe p.2 this).elim
      · intro hpE
        exact (hp hpE.1).elim
  -- `epigraph A f = (A ×ˢ univ) ∩ epigraph univ f` is convex.
  have hep' :
      epigraph A f =
        (Set.prod A (Set.univ : Set Real)) ∩ epigraph (Set.univ : Set (Fin n → Real)) f := by
    ext p
    constructor
    · intro hpE
      refine ⟨⟨hpE.1, Set.mem_univ p.2⟩, ?_⟩
      exact ⟨Set.mem_univ p.1, hpE.2⟩
    · rintro ⟨hpProd, hpE⟩
      exact ⟨hpProd.1, hpE.2⟩
  rw [hep, hep']
  have hprod : Convex ℝ (Set.prod A (Set.univ : Set Real)) :=
    hA.prod (convex_univ : Convex ℝ (Set.univ : Set Real))
  exact hprod.inter hf

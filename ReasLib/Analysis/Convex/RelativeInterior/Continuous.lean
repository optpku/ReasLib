/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xinyi Guo, Zaiwen Wen
-/

public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
public import ReasLib.Analysis.Convex.ProperFunctionOn
import ReasLib.Analysis.Convex.Continuous
import ReasLib.Analysis.Convex.ImproperFunction
import ReasLib.Topology.Instances.EReal.Function
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Continuity on relative interiors of effective domains

An extended-real convex function on a finite-dimensional real coordinate
space is continuous on the relative interior of its effective domain
and on every relatively open convex subset of that domain. For a proper
function the proof uses the continuity of its real part. In the improper
case the function is constant at negative infinity on the relative
interior. A convex real-valued function on the whole coordinate space is
therefore continuous everywhere.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Sections 7 and 10.
-/

public section

/-- If the real part of an extended-real function is convex on its effective domain, it is
continuous on the Euclidean relative interior of that domain. -/
lemma continuousOn_toReal_on_ri_effectiveDomain {n : Nat} {f : (Fin n → Real) → EReal}
    (hg : ConvexOn ℝ (effectiveDomain (Set.univ : Set (Fin n → Real)) f) (fun x => (f x).toReal)) :
    ContinuousOn (fun x : EuclideanSpace Real (Fin n) => (f x).toReal)
      (euclideanRelativeInterior n
        ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → Real)) f)) := by
  classical
  set C : Set (EuclideanSpace Real (Fin n)) :=
    (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
      effectiveDomain (Set.univ : Set (Fin n → Real)) f
  let A : EuclideanSpace Real (Fin n) →ₗ[Real] (Fin n → Real) :=
    (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).toLinearMap
  have hconv' :
      ConvexOn ℝ (A ⁻¹' effectiveDomain (Set.univ : Set (Fin n → Real)) f)
        ((fun x => (f x).toReal) ∘ A) :=
    (ConvexOn.comp_linearMap (hf := hg) A)
  have hconv : ConvexOn ℝ C (fun x : EuclideanSpace Real (Fin n) => (f x).toReal) := by
    simpa [C, A, Function.comp, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv] using! hconv'
  rw [euclideanRelativeInterior_eq_intrinsicInterior]
  exact hconv.continuousOn_intrinsicInterior

/-- A proper convex extended-real function is continuous on the Euclidean relative interior
of its effective domain. -/
lemma convexFunction_continuousOn_ri_effectiveDomain_of_proper {n : Nat}
    {f : (Fin n → Real) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) :
    ContinuousOn (fun x : EuclideanSpace Real (Fin n) => f x)
      (euclideanRelativeInterior n
        ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → Real)) f)) := by
  have hfinite := (properConvexFunctionOn_iff_effectiveDomain_nonempty_finite Set.univ f).mp hf
  have hconv := (convexFunctionOn_univ_iff_is_convex_function f).mp hf.1
  have hconv_toReal :
      ConvexOn ℝ (effectiveDomain (Set.univ : Set (Fin n → Real)) f) (fun x => (f x).toReal) := by
    have h := convexOn_toReal_of_is_convex_function hconv
      (fun x _ => hf.2.2 x (Set.mem_univ x))
    simpa [effective_domain, effectiveDomain_eq] using h
  refine continuousOn_ereal_of_toReal (f := fun x : EuclideanSpace Real (Fin n) => f x)
    (continuousOn_toReal_on_ri_effectiveDomain (f := f) hconv_toReal) ?_
  intro x hx
  exact hfinite.2.2 x ((euclideanRelativeInterior_subset_closure n _).1 hx)

/-- A convex extended-real function is continuous relative to the Euclidean relative interior
of its effective domain. -/
theorem convexFunction_continuousOn_ri_effectiveDomain {n : Nat}
    {f : (Fin n → Real) → EReal} (hf : ConvexFunction f) :
    ContinuousOn (fun x : EuclideanSpace Real (Fin n) => f x)
      (euclideanRelativeInterior n
        ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → Real)) f)) := by
  classical
  by_cases hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f
  · simpa using
      (convexFunction_continuousOn_ri_effectiveDomain_of_proper (f := f) hproper)
  · set s :
        Set (EuclideanSpace Real (Fin n)) :=
      euclideanRelativeInterior n
        ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → Real)) f) with hs
    have hconv : ConvexFunctionOn (Set.univ : Set (Fin n → Real)) f := by
      simpa [ConvexFunction] using hf
    have himproper :
        ImproperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f := ⟨hconv, hproper⟩
    have hEq : Set.EqOn (fun x : EuclideanSpace Real (Fin n) => f x)
        (fun _ : EuclideanSpace Real (Fin n) => (⊥ : EReal)) s := by
      intro x hx
      have hbot :
          f x = (⊥ : EReal) := by
        simpa [hs] using
          improperConvexFunctionOn_eq_bot_on_ri_effectiveDomain (f := f) himproper x hx
      simp [hbot]
    have hconst :
        ContinuousOn (fun _ : EuclideanSpace Real (Fin n) => (⊥ : EReal)) s :=
      continuousOn_const
    have hcont := hconst.congr hEq
    simpa [hs] using hcont

/-- An extended-real convex function on the whole coordinate space is continuous on every
relatively open convex subset of its effective domain. -/
theorem convexFunctionOn_continuousOn_of_relOpen_effectiveDomain {n : Nat}
    {f : (Fin n → Real) → EReal} (hf : ConvexFunctionOn (Set.univ : Set (Fin n → Real)) f)
    {C : Set (Fin n → Real)} (hCconv : Convex ℝ C)
    (hCsub : C ⊆ effectiveDomain (Set.univ : Set (Fin n → Real)) f)
    (hCrelOpen : euclideanRelativelyOpen n
      ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹' C)) :
    ContinuousOn f C := by
  classical
  set CE : Set (EuclideanSpace Real (Fin n)) :=
    (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹' C
  -- Extend `f` by `⊤` outside `C` so that `C` becomes the effective domain.
  let g : (Fin n → Real) → EReal := fun x => if x ∈ C then f x else (⊤ : EReal)
  have hEq : Set.EqOn f g C := by
    intro x hx
    simp [g, hx]
  have hdomg : effectiveDomain (Set.univ : Set (Fin n → Real)) g = C := by
    ext x
    constructor
    · intro hxdomg
      have hxlt : g x < (⊤ : EReal) := by
        simpa [effectiveDomain_eq] using hxdomg
      by_cases hxC : x ∈ C
      · exact hxC
      · exfalso
        simp [g, hxC] at hxlt
    · intro hxC
      have hxdomf : x ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f := hCsub hxC
      have hxlt : f x < (⊤ : EReal) := by
        have hx' : x ∈ (Set.univ : Set (Fin n → Real)) ∧ f x < (⊤ : EReal) := by
          simpa [effectiveDomain_eq] using hxdomf
        exact hx'.2
      have hxlt' : g x < (⊤ : EReal) := by simpa [g, hxC] using hxlt
      have : x ∈ {x | x ∈ (Set.univ : Set (Fin n → Real)) ∧ g x < (⊤ : EReal)} :=
        ⟨by simp, hxlt'⟩
      simpa [effectiveDomain_eq] using this
  -- Convexity is preserved under extension by `⊤` outside a convex set.
  have hconv_epi_univ : Convex ℝ (epigraph (Set.univ : Set (Fin n → Real)) f) := by
    simpa [ConvexFunctionOn] using hf
  have hconv_epi_C : Convex ℝ (epigraph C f) := by
    intro p hp q hq a b ha hb hab
    have hp' : p.1 ∈ C ∧ f p.1 ≤ (p.2 : EReal) := hp
    have hq' : q.1 ∈ C ∧ f q.1 ≤ (q.2 : EReal) := hq
    have hpU : p ∈ epigraph (Set.univ : Set (Fin n → Real)) f := ⟨by trivial, hp'.2⟩
    have hqU : q ∈ epigraph (Set.univ : Set (Fin n → Real)) f := ⟨by trivial, hq'.2⟩
    have hcombU :
        a • p + b • q ∈ epigraph (Set.univ : Set (Fin n → Real)) f :=
      hconv_epi_univ hpU hqU ha hb hab
    have hcombC : (a • p + b • q).1 ∈ C := by
      simpa using hCconv hp'.1 hq'.1 ha hb hab
    exact ⟨hcombC, hcombU.2⟩
  have hepigraph :
      epigraph (Set.univ : Set (Fin n → Real)) g = epigraph C f := by
    ext p
    constructor
    · intro hp
      have hp' : (Set.univ : Set (Fin n → Real)) p.1 ∧ g p.1 ≤ (p.2 : EReal) := by
        simpa [epigraph] using hp
      have hle : g p.1 ≤ (p.2 : EReal) := hp'.2
      by_cases hC : p.1 ∈ C
      · have hle' : f p.1 ≤ (p.2 : EReal) := by simpa [g, hC] using hle
        exact ⟨hC, hle'⟩
      · simp [g, hC] at hle
    · intro hp
      refine ⟨by trivial, ?_⟩
      have hgpf : g p.1 = f p.1 := ite_eq_left hp.1
      simpa [hgpf] using hp.2
  have hg : ConvexFunction g := by
    unfold ConvexFunction ConvexFunctionOn
    -- `epi g = epi f` over `C`, and convexity on `C` follows from convexity on `univ`.
    simpa [hepigraph] using hconv_epi_C
  have hcontg :
      ContinuousOn (fun x : EuclideanSpace Real (Fin n) => g (x : Fin n → Real))
        (euclideanRelativeInterior n
          ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → Real)) g)) :=
    convexFunction_continuousOn_ri_effectiveDomain (n := n) (f := g) hg
  have hpre :
      ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → Real)) g) = CE := by
    simp [CE, hdomg]
  have hcontgCE_ri :
      ContinuousOn (fun x : EuclideanSpace Real (Fin n) => g (x : Fin n → Real))
        (euclideanRelativeInterior n CE) := by
    simpa [hpre] using hcontg
  have hCrelOpen' : euclideanRelativeInterior n CE = CE := by
    simpa [euclideanRelativelyOpen, CE] using hCrelOpen
  have hcontgCE :
      ContinuousOn (fun x : EuclideanSpace Real (Fin n) => g (x : Fin n → Real)) CE := by
    simpa [hCrelOpen'] using hcontgCE_ri
  -- Pull back continuity along `toLp` to conclude continuity of `g` on `C`.
  have hcont_toLp :
      Continuous
        (fun x : Fin n → Real =>
          (WithLp.toLp (p := (2 : ENNReal)) x : EuclideanSpace Real (Fin n))) := by
    simpa [EuclideanSpace] using
      (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : Fin n => Real))
  have hmap :
      Set.MapsTo
        (fun x : Fin n → Real =>
          (WithLp.toLp (p := (2 : ENNReal)) x : EuclideanSpace Real (Fin n))) C CE := by
    intro x hx
    -- `toLp` is a section of `ofLp`, so this lands back in `C`.
    simpa [CE, WithLp.ofLp_toLp] using hx
  have hcontgC :
      ContinuousOn (fun x : Fin n → Real => g x) C := by
    have hcomp :
        ContinuousOn
          (fun x : Fin n → Real =>
            (fun y : EuclideanSpace Real (Fin n) => g (y : Fin n → Real))
              (WithLp.toLp (p := (2 : ENNReal)) x))
          C :=
      hcontgCE.comp hcont_toLp.continuousOn hmap
    refine hcomp.congr ?_
    intro x hx
    simp
  exact hcontgC.congr hEq

/-- A real-valued function on the whole coordinate space is continuous if its coercion to
`EReal` has convex epigraph. -/
theorem convexFunctionOn_continuous_of_real {n : Nat} {f : (Fin n → Real) → Real}
    (hf : ConvexFunctionOn (Set.univ : Set (Fin n → Real)) (fun x => (f x : EReal))) :
    Continuous f := by
  classical
  have hCsub :
      (Set.univ : Set (Fin n → Real)) ⊆
        effectiveDomain (Set.univ : Set (Fin n → Real)) (fun x => (f x : EReal)) := by
    simp [effectiveDomain_univ_coe_real (n := n) f]
  have hCrelOpen :
      euclideanRelativelyOpen n
        ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
          (Set.univ : Set (Fin n → Real))) := by
    simpa using (euclideanRelativelyOpen_univ n)
  have hcontOn :
      ContinuousOn (fun x : Fin n → Real => (f x : EReal)) (Set.univ : Set (Fin n → Real)) :=
    convexFunctionOn_continuousOn_of_relOpen_effectiveDomain (n := n)
      (f := fun x => (f x : EReal)) hf (C := Set.univ) (hCconv := convex_univ)
      (hCsub := hCsub) (hCrelOpen := hCrelOpen)
  have hcont : Continuous (fun x : Fin n → Real => (f x : EReal)) := by
    exact (continuousOn_univ).1 hcontOn
  exact (EReal.continuous_coe_iff (f := f)).1 hcont

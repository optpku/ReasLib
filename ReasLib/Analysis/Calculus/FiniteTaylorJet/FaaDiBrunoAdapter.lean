/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Calculus.FiniteTaylorJet.Operations
public import ReasLib.Analysis.Calculus.FiniteTaylorJet.Ext
public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno

/-!
# Faà di Bruno composition for finite Taylor jets

For an inner map that is Cᵐ at the base point and an outer map that is Cᵐ at its
image, Mathlib's Faà di Bruno formula computes the iterated Fréchet derivatives
of the composite through order m. Dividing the degree-n formula by n factorial
gives the corresponding coefficient of its finite Taylor jet.

The difference between coefficients of two composites splits into an inner-map
variation and an outer-map variation. The intermediate composition uses the
first outer map's derivative series at the image under the second inner map.
-/

public section

namespace FiniteTaylorJet

universe u v w

variable {E : Type u} {F : Type v} {G : Type w}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- If `f` is `C^m` at `x` and `g` is `C^m` at `f x`, then for `n ≤ m` the
`n`th iterated derivative of `g ∘ f` is the Faà di Bruno Taylor composition of their
derivative series. -/
theorem iteratedFDeriv_comp_eq_taylorComp
    {m n : ℕ} {f : E → F} {g : F → G} {x : E}
    (hf : ContDiffAt ℝ m f x) (hg : ContDiffAt ℝ m g (f x))
    (hn : n ≤ m) :
    iteratedFDeriv ℝ n (g ∘ f) x =
      (ftaylorSeries ℝ g (f x)).taylorComp (ftaylorSeries ℝ f x) n := by
  have hnm : (n : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by
    exact_mod_cast hn
  exact iteratedFDeriv_comp hg hf hnm

/-- If `f` is `C^m` at `x` and `g` is `C^m` at `f x`, then for `n ≤ m` the
degree-`n` coefficient of the derivative-constructed jet of `g ∘ f` is the
factorial-normalized Faà di Bruno Taylor composition coefficient. -/
theorem ofFunction_coeff_comp_eq_taylorComp
    {m n : ℕ} {f : E → F} {g : F → G} {x : E}
    (hf : ContDiffAt ℝ m f x) (hg : ContDiffAt ℝ m g (f x))
    (hn : n ≤ m) :
    (ofFunction ℝ m (g ∘ f) x).coeff ⟨n, Nat.lt_succ_iff.mpr hn⟩ =
      ((n.factorial : ℝ)⁻¹) •
        (ftaylorSeries ℝ g (f x)).taylorComp (ftaylorSeries ℝ f x) n := by
  rw [coeff_ofFunction]
  exact congrArg (fun T ↦ ((n.factorial : ℝ)⁻¹) • T)
    (iteratedFDeriv_comp_eq_taylorComp hf hg hn)

/-- The factorial-normalized Faà di Bruno Taylor composition of the derivative series
of `f` at `x` and `g` at `f x`, truncated through degree `m`. This construction requires
no smoothness assumptions. -/
noncomputable def normalizedTaylorCompJet
    (m : ℕ) (f : E → F) (g : F → G) (x : E) : FiniteTaylorJet ℝ E G m :=
  { coeff := fun n ↦
      ((n : ℕ).factorial : ℝ)⁻¹ •
        (ftaylorSeries ℝ g (f x)).taylorComp (ftaylorSeries ℝ f x) (n : ℕ) }

/-- If `f` is `C^m` at `x` and `g` is `C^m` at `f x`, then the derivative-constructed
jet of `g ∘ f` through degree `m` equals the factorial-normalized Faà di Bruno Taylor
composition jet. -/
theorem ofFunction_comp_eq_normalizedTaylorCompJet
    {m : ℕ} {f : E → F} {g : F → G} {x : E}
    (hf : ContDiffAt ℝ m f x) (hg : ContDiffAt ℝ m g (f x)) :
    ofFunction ℝ m (g ∘ f) x = normalizedTaylorCompJet m f g x := by
  apply ext_coeff
  intro n
  exact ofFunction_coeff_comp_eq_taylorComp hf hg (Nat.lt_succ_iff.mp n.isLt)

/-- If `f₁` and `f₂` are `C^m` at `x` and each `gᵢ` is `C^m` at `fᵢ x`, then for
`n ≤ m` the difference of the degree-`n` derivative-constructed composite jet coefficients
is the factorial-normalized difference of the corresponding Faà di Bruno Taylor
compositions. -/
theorem ofFunction_composite_coeff_sub_eq_taylorComp_sub
    {m n : ℕ} {f₁ f₂ : E → F} {g₁ g₂ : F → G} {x : E}
    (hf₁ : ContDiffAt ℝ m f₁ x) (hf₂ : ContDiffAt ℝ m f₂ x)
    (hg₁ : ContDiffAt ℝ m g₁ (f₁ x)) (hg₂ : ContDiffAt ℝ m g₂ (f₂ x))
    (hn : n ≤ m) :
    (ofFunction ℝ m (g₁ ∘ f₁) x).coeff ⟨n, Nat.lt_succ_iff.mpr hn⟩ -
        (ofFunction ℝ m (g₂ ∘ f₂) x).coeff ⟨n, Nat.lt_succ_iff.mpr hn⟩ =
      ((n.factorial : ℝ)⁻¹) •
        ((ftaylorSeries ℝ g₁ (f₁ x)).taylorComp
            (ftaylorSeries ℝ f₁ x) n -
          (ftaylorSeries ℝ g₂ (f₂ x)).taylorComp
            (ftaylorSeries ℝ f₂ x) n) := by
  rw [ofFunction_coeff_comp_eq_taylorComp hf₁ hg₁ hn,
    ofFunction_coeff_comp_eq_taylorComp hf₂ hg₂ hn, smul_sub]

/-- If `f₁` and `f₂` are `C^m` at `x` and each `gᵢ` is `C^m` at `fᵢ x`, then for
`n ≤ m` the difference of the degree-`n` derivative-constructed composite jet coefficients
splits into factorial-normalized inner-map and outer-map variations of the Faà di Bruno
Taylor compositions, with intermediate outer derivative series given by `g₁` at `f₂ x`. -/
theorem ofFunction_composite_coeff_sub_decompose
    {m n : ℕ} {f₁ f₂ : E → F} {g₁ g₂ : F → G} {x : E}
    (hf₁ : ContDiffAt ℝ m f₁ x) (hf₂ : ContDiffAt ℝ m f₂ x)
    (hg₁ : ContDiffAt ℝ m g₁ (f₁ x)) (hg₂ : ContDiffAt ℝ m g₂ (f₂ x))
    (hn : n ≤ m) :
    (ofFunction ℝ m (g₁ ∘ f₁) x).coeff ⟨n, Nat.lt_succ_iff.mpr hn⟩ -
        (ofFunction ℝ m (g₂ ∘ f₂) x).coeff ⟨n, Nat.lt_succ_iff.mpr hn⟩ =
      ((n.factorial : ℝ)⁻¹) •
        (((ftaylorSeries ℝ g₁ (f₁ x)).taylorComp
              (ftaylorSeries ℝ f₁ x) n -
            (ftaylorSeries ℝ g₁ (f₂ x)).taylorComp
              (ftaylorSeries ℝ f₂ x) n) +
          ((ftaylorSeries ℝ g₁ (f₂ x)).taylorComp
              (ftaylorSeries ℝ f₂ x) n -
            (ftaylorSeries ℝ g₂ (f₂ x)).taylorComp
              (ftaylorSeries ℝ f₂ x) n)) := by
  rw [ofFunction_coeff_comp_eq_taylorComp hf₁ hg₁ hn,
    ofFunction_coeff_comp_eq_taylorComp hf₂ hg₂ hn, smul_add]
  simp only [smul_sub]
  abel

end FiniteTaylorJet

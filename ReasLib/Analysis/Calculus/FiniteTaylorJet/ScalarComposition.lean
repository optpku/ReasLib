/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Calculus.FiniteTaylorJet.PeanoComparison
public import ReasLib.Analysis.Calculus.FiniteTaylorJet.Uniform
public section

/-!
# Scalar composition of finite Taylor jets

For a one-dimensional source, the formal composition of derivative-constructed finite
Taylor jets agrees with the derivative-constructed jet of the composite.  The proof uses
the uniform Peano composition theorem, so it does not expose the combinatorial definition
of formal jet composition.
-/

open Filter
open scoped Topology

universe u v w

namespace FiniteTaylorJet

variable {Theta : Type u} {F : Type v}
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Each member indexed by `theta ∈ K` of a uniform scalar-source jet family has
remainder `o(h ^ m)` as `h → 0`. -/
theorem IsUniformOn.scalarRemainder_isLittleO {m : ℕ} {f : Theta → ℝ → F}
    {J : Theta → FiniteTaylorJet ℝ ℝ F m} {x : ℝ} {K : Set Theta}
    (hJ : FiniteTaylorJet.IsUniformOn f J x K) {theta : Theta} (htheta : theta ∈ K) :
    (fun h : ℝ => (J theta).remainder (f theta) x h) =o[nhds 0]
      (fun h : ℝ => h ^ m) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨delta, hdelta, hbound⟩ :=
    IsUniformRemainderOn.bound (hJ.remainder c hc)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hdelta] with h hh
  have hsmall : ‖h‖ < delta := by
    simpa only [Metric.mem_ball, dist_zero_right] using hh
  have hb := hbound theta htheta h hsmall
  simpa only [Real.rpow_natCast, norm_pow] using hb

/-- If `f : ℝ → F` is `C^m` at `x` and `g : F → G` is `C^m` at `f x`, formal
composition of their derivative-constructed order-`m` jets equals the derivative-constructed
jet of `g ∘ f` at `x`. -/
theorem comp_ofFunction_scalar {m : ℕ} {f : ℝ → F} {G : Type w}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : F → G} {x : ℝ}
    (hf : ContDiffAt ℝ m f x) (hg : ContDiffAt ℝ m g (f x)) :
    comp (ofFunction ℝ m g (f x)) (ofFunction ℝ m f x) =
      ofFunction ℝ m (g ∘ f) x := by
  have hfFamily :
      ∀ theta ∈ ({0} : Set ℝ),
        ContDiffAt ℝ m (Function.uncurry (fun _ : ℝ => f)) (theta, x) := by
    intro theta htheta
    change ContDiffAt ℝ m (f ∘ Prod.snd) (theta, x)
    exact hf.comp (theta, x) contDiffAt_snd
  have hgFamily :
      ∀ theta ∈ ({0} : Set ℝ),
        ContDiffAt ℝ m (Function.uncurry (fun _ : ℝ => g)) (theta, f x) := by
    intro theta htheta
    change ContDiffAt ℝ m (g ∘ Prod.snd) (theta, f x)
    exact hg.comp (theta, f x) contDiffAt_snd
  have hP := isUniformOn_of_contDiffAt m (fun _ : ℝ => f) x
    ({0} : Set ℝ) isCompact_singleton hfFamily
  have hQ := isUniformOn_of_contDiffAt m (fun _ : ℝ => g) (f x)
    ({0} : Set ℝ) isCompact_singleton hgFamily
  have hbase : ∀ theta ∈ ({0} : Set ℝ), (fun _ : ℝ => f) theta x = f x := by
    intro theta htheta
    rfl
  have hcomp := hP.comp hQ hbase
  let J := comp (ofFunction ℝ m g (f x)) (ofFunction ℝ m f x)
  let Kjet := ofFunction ℝ m (g ∘ f) x
  apply eq_of_eval_sub_isLittleO J Kjet
  have hJremRaw := hcomp.scalarRemainder_isLittleO (Set.mem_singleton 0)
  have hcomposite : (fun z : ℝ => g (f z)) = g ∘ f := rfl
  rw [hcomposite] at hJremRaw
  have hJrem :
      (fun h : ℝ => J.remainder (g ∘ f) x h) =o[nhds 0]
        (fun h : ℝ => h ^ m) := by
    simpa only [J] using hJremRaw
  have hgf : ContDiffAt ℝ m (g ∘ f) x := hg.comp x hf
  have hKrem :
      (fun h : ℝ => Kjet.remainder (g ∘ f) x h) =o[nhds 0]
        (fun h : ℝ => h ^ m) := by
    exact remainder_ofFunction_isLittleO hgf
  refine (hKrem.sub hJrem).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards
  intro h
  simp only [J, Kjet, remainder_def]
  abel

/-- If `f : ℝ → F` is `C^m` at `x` and `g : F → G` is `C^m` at `f x`, every retained
coefficient map of the formal composition of their derivative-constructed jets equals the
corresponding coefficient map of the derivative-constructed jet of `g ∘ f` at `x`. -/
theorem coeff_comp_ofFunction_scalar {m : ℕ} {f : ℝ → F} {G : Type w}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : F → G} {x : ℝ}
    (hf : ContDiffAt ℝ m f x) (hg : ContDiffAt ℝ m g (f x))
    (n : Fin (m + 1)) :
    (comp (ofFunction ℝ m g (f x)) (ofFunction ℝ m f x)).coeff n =
      (ofFunction ℝ m (g ∘ f) x).coeff n := by
  rw [comp_ofFunction_scalar hf hg]

end FiniteTaylorJet

namespace FiniteTaylorJet

variable {F : Type v} {G : Type w}
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Evaluating a scalar-source finite Taylor jet coefficient on the all-ones tuple gives
the corresponding iterated Fréchet derivative on that tuple divided by the degree factorial. -/
theorem coeff_ofFunction_apply_one
    {m : ℕ} {f : ℝ → F} {x : ℝ} (n : Fin (m + 1)) :
    (ofFunction ℝ m f x).coeff n (fun _ : Fin (n : ℕ) ↦ (1 : ℝ)) =
      ((n : ℕ).factorial : ℝ)⁻¹ •
        iteratedFDeriv ℝ (n : ℕ) f x (fun _ : Fin (n : ℕ) ↦ (1 : ℝ)) := by
  exact coeff_ofFunction_apply m f x n (fun _ : Fin (n : ℕ) ↦ (1 : ℝ))

/-- If `f` is `C^m` at `x` and `g` is `C^m` at `f x`, evaluating a retained coefficient of
the formal composition of their finite Taylor jets on the all-ones tuple gives the
factorial-normalized iterated Fréchet derivative of `g ∘ f` on that tuple. -/
theorem coeff_comp_ofFunction_apply_one
    {m : ℕ} {f : ℝ → F} {g : F → G} {x : ℝ}
    (hf : ContDiffAt ℝ m f x) (hg : ContDiffAt ℝ m g (f x))
    (n : Fin (m + 1)) :
    (comp (ofFunction ℝ m g (f x)) (ofFunction ℝ m f x)).coeff n
        (fun _ : Fin (n : ℕ) ↦ (1 : ℝ)) =
      ((n : ℕ).factorial : ℝ)⁻¹ •
        iteratedFDeriv ℝ (n : ℕ) (g ∘ f) x
          (fun _ : Fin (n : ℕ) ↦ (1 : ℝ)) := by
  rw [comp_ofFunction_scalar hf hg]
  exact coeff_ofFunction_apply_one n

/-- When two scalar-source finite Taylor jets are identified with formal compositions of
derivative-constructed jets, their coefficient secant on the all-ones tuple splits into
inner and outer secants through the composition of the first outer jet with the second inner
jet. This holds at every retained degree. -/
theorem coeff_sub_apply_one_split_of_comp_eq
    {m : ℕ} {J₁ J₀ : FiniteTaylorJet ℝ ℝ G m}
    {f₁ f₀ : ℝ → F} {g₁ g₀ : F → G} {x₁ x₀ : ℝ}
    (h₁ : J₁ =
      comp (ofFunction ℝ m g₁ (f₁ x₁)) (ofFunction ℝ m f₁ x₁))
    (h₀ : J₀ =
      comp (ofFunction ℝ m g₀ (f₀ x₀)) (ofFunction ℝ m f₀ x₀))
    (n : Fin (m + 1)) :
    (J₁.coeff n - J₀.coeff n) (fun _ : Fin (n : ℕ) ↦ (1 : ℝ)) =
      ((comp (ofFunction ℝ m g₁ (f₁ x₁))
          (ofFunction ℝ m f₁ x₁)).coeff n -
        (comp (ofFunction ℝ m g₁ (f₁ x₁))
          (ofFunction ℝ m f₀ x₀)).coeff n)
          (fun _ : Fin (n : ℕ) ↦ (1 : ℝ)) +
      ((comp (ofFunction ℝ m g₁ (f₁ x₁))
          (ofFunction ℝ m f₀ x₀)).coeff n -
        (comp (ofFunction ℝ m g₀ (f₀ x₀))
          (ofFunction ℝ m f₀ x₀)).coeff n)
          (fun _ : Fin (n : ℕ) ↦ (1 : ℝ)) := by
  rw [h₁, h₀]
  simp only [sub_apply]
  abel

/-- When two scalar-source finite Taylor jets are identified with formal compositions and each
inner and outer function is `C^m` at its respective base point, the coefficient secant on the
all-ones tuple equals the secant of the corresponding iterated Fréchet derivatives on that
tuple scaled by the inverse degree factorial. -/
theorem coeff_sub_apply_one_eq_iteratedFDeriv_sub
    {m : ℕ} {J₁ J₀ : FiniteTaylorJet ℝ ℝ G m}
    {f₁ f₀ : ℝ → F} {g₁ g₀ : F → G} {x₁ x₀ : ℝ}
    (h₁ : J₁ =
      comp (ofFunction ℝ m g₁ (f₁ x₁)) (ofFunction ℝ m f₁ x₁))
    (h₀ : J₀ =
      comp (ofFunction ℝ m g₀ (f₀ x₀)) (ofFunction ℝ m f₀ x₀))
    (hf₁ : ContDiffAt ℝ m f₁ x₁) (hg₁ : ContDiffAt ℝ m g₁ (f₁ x₁))
    (hf₀ : ContDiffAt ℝ m f₀ x₀) (hg₀ : ContDiffAt ℝ m g₀ (f₀ x₀))
    (n : Fin (m + 1)) :
    (J₁.coeff n - J₀.coeff n) (fun _ : Fin (n : ℕ) ↦ (1 : ℝ)) =
      ((n : ℕ).factorial : ℝ)⁻¹ •
        (iteratedFDeriv ℝ (n : ℕ) (g₁ ∘ f₁) x₁
            (fun _ : Fin (n : ℕ) ↦ (1 : ℝ)) -
          iteratedFDeriv ℝ (n : ℕ) (g₀ ∘ f₀) x₀
            (fun _ : Fin (n : ℕ) ↦ (1 : ℝ))) := by
  rw [h₁, h₀, sub_apply,
    coeff_comp_ofFunction_apply_one hf₁ hg₁ n,
    coeff_comp_ofFunction_apply_one hf₀ hg₀ n, smul_sub]

end FiniteTaylorJet

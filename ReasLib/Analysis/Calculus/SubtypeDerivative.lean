/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Perfect
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Tactic.Linarith

/-!
# Derivatives of functions on set subtypes

For a real function on a subset of the line, the subtype derivative is
defined by a punctured difference quotient. For a function between
Euclidean spaces with a restricted domain, the analogous definition uses
the normalized linearization error at a limit point. For a restriction of
an ambient function it agrees with the Fréchet derivative within the set
at such points, and the derivative is unique at interior points.

The module defines successive scalar derivatives by zero extension and
within-set differentiation. It compares the recursion with iterated
within-set derivatives and defines finite-order differentiability and
smoothness on real sets without isolated points.
-/

@[expose] public section

/-- A scalar is a derivative of a real function on a set subtype when the
punctured difference quotients converge to that scalar. -/
def HasDerivativeInOneVariableAt
    (E : Set ℝ) (f : E → ℝ) (x₀ : E) (L : ℝ) : Prop :=
  Filter.Tendsto
    (fun x : E => (f x - f x₀) / ((x : ℝ) - (x₀ : ℝ)))
    (nhdsWithin x₀ {x : E | (x : ℝ) ≠ (x₀ : ℝ)})
    (nhds L)

/-- At a limit point of a real domain, convergence of the difference quotient
to a scalar is equivalent to vanishing normalized absolute linearization error. -/
lemma hasDerivativeInOneVariableAt_iff_tendsto_normErrorRatio_zero
    (E : Set ℝ) (f : E → ℝ) (x₀ : E) (L : ℝ)
    (hlimit : (x₀ : ℝ) ∈ closure (E \ {(x₀ : ℝ)})) :
    HasDerivativeInOneVariableAt E f x₀ L ↔
      Filter.Tendsto
        (fun x : E =>
          |f x - (f x₀ + L * ((x : ℝ) - (x₀ : ℝ)))| /
            |(x : ℝ) - (x₀ : ℝ)|)
        (nhdsWithin x₀ {x : E | (x : ℝ) ≠ (x₀ : ℝ)})
        (nhds (0 : ℝ)) := by
  let punctured : Set E := {x : E | (x : ℝ) ≠ (x₀ : ℝ)}
  let quotient : E → ℝ := fun x => (f x - f x₀) / ((x : ℝ) - (x₀ : ℝ))
  let errorRatio : E → ℝ :=
    fun x =>
      |f x - (f x₀ + L * ((x : ℝ) - (x₀ : ℝ)))| /
        |(x : ℝ) - (x₀ : ℝ)|
  have hEventualEq :
      errorRatio =ᶠ[nhdsWithin x₀ punctured]
        (fun x : E => |quotient x - L|) := by
    filter_upwards [self_mem_nhdsWithin (a := x₀) (s := punctured)] with x hx
    change (x : ℝ) ≠ (x₀ : ℝ) at hx
    change |f x - (f x₀ + L * ((x : ℝ) - (x₀ : ℝ)))| /
        |(x : ℝ) - (x₀ : ℝ)| =
      |((f x - f x₀) / ((x : ℝ) - (x₀ : ℝ))) - L|
    set d : ℝ := (x : ℝ) - (x₀ : ℝ)
    have hd : d ≠ 0 := by
      exact sub_ne_zero.mpr hx
    calc
      |f x - (f x₀ + L * ((x : ℝ) - (x₀ : ℝ)))| / |(x : ℝ) - (x₀ : ℝ)|
          = |(f x - (f x₀ + L * ((x : ℝ) - (x₀ : ℝ)))) /
              ((x : ℝ) - (x₀ : ℝ))| := by
            rw [← abs_div]
      _ = |((f x - f x₀) / ((x : ℝ) - (x₀ : ℝ))) - L| := by
            congr 1
            field_simp [hd, d]
            ring
  constructor
  · intro hDeriv
    have hQuotient :
        Filter.Tendsto quotient (nhdsWithin x₀ punctured) (nhds L) := by
      simpa [HasDerivativeInOneVariableAt, punctured, quotient] using hDeriv
    have hNormSub :
        Filter.Tendsto (fun x : E => ‖quotient x - L‖)
          (nhdsWithin x₀ punctured) (nhds (0 : ℝ)) := by
      exact (tendsto_iff_norm_sub_tendsto_zero).1 hQuotient
    have hAbsSub :
        Filter.Tendsto (fun x : E => |quotient x - L|)
          (nhdsWithin x₀ punctured) (nhds (0 : ℝ)) := by
      simpa [Real.norm_eq_abs] using hNormSub
    have hErrorRatio :
        Filter.Tendsto errorRatio (nhdsWithin x₀ punctured) (nhds (0 : ℝ)) := by
      exact Filter.Tendsto.congr' hEventualEq.symm hAbsSub
    simpa [punctured, errorRatio] using hErrorRatio
  · intro hError
    have hErrorRatio :
        Filter.Tendsto errorRatio (nhdsWithin x₀ punctured) (nhds (0 : ℝ)) := by
      simpa [punctured, errorRatio] using hError
    have hAbsSub :
        Filter.Tendsto (fun x : E => |quotient x - L|)
          (nhdsWithin x₀ punctured) (nhds (0 : ℝ)) := by
      exact Filter.Tendsto.congr' hEventualEq hErrorRatio
    have hNormSub :
        Filter.Tendsto (fun x : E => ‖quotient x - L‖)
          (nhdsWithin x₀ punctured) (nhds (0 : ℝ)) := by
      simpa [Real.norm_eq_abs] using hAbsSub
    have hQuotient :
        Filter.Tendsto quotient (nhdsWithin x₀ punctured) (nhds L) := by
      exact (tendsto_iff_norm_sub_tendsto_zero).2 hNormSub
    simpa [HasDerivativeInOneVariableAt, punctured, quotient] using hQuotient

/-- A linear map is a derivative of a Euclidean-valued function on a set subtype
when the basepoint is a limit point of the punctured domain and the normalized
linearization error tends to zero along punctured subtype neighborhoods. -/
def HasDerivativeInSeveralVariablesAt
    (n m : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (f : E → EuclideanSpace ℝ (Fin m))
    (x₀ : E)
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) : Prop :=
  ((x₀ : EuclideanSpace ℝ (Fin n)) ∈ closure (E \ {(x₀ : EuclideanSpace ℝ (Fin n))})) ∧
    Filter.Tendsto
      (fun x : E =>
        ‖f x - (f x₀ + L ((x : EuclideanSpace ℝ (Fin n)) - (x₀ : EuclideanSpace ℝ (Fin n))))‖ /
          ‖(x : EuclideanSpace ℝ (Fin n)) - (x₀ : EuclideanSpace ℝ (Fin n))‖)
      (nhdsWithin x₀ {x : E | x ≠ x₀})
      (nhds (0 : ℝ))

/-- For an ambient Euclidean function restricted to a set, the subtype derivative
condition is equivalent to being a limit point of the punctured set together with
having the corresponding continuous Fréchet derivative within the set. -/
theorem hasDerivativeInSeveralVariablesAt_iff_hasFDerivWithinAt
    (n m : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : E)
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    HasDerivativeInSeveralVariablesAt n m E (fun x : E => g x) x₀ L ↔
      ((x₀ : EuclideanSpace ℝ (Fin n)) ∈ closure (E \ {(x₀ : EuclideanSpace ℝ (Fin n))})) ∧
        HasFDerivWithinAt g (LinearMap.toContinuousLinearMap L) E
          (x₀ : EuclideanSpace ℝ (Fin n)) := by
  let θ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x =>
      ‖x - (x₀ : EuclideanSpace ℝ (Fin n))‖⁻¹ *
        ‖g x - g (x₀ : EuclideanSpace ℝ (Fin n)) -
          (LinearMap.toContinuousLinearMap L) (x - (x₀ : EuclideanSpace ℝ (Fin n)))‖
  let ψ : E → ℝ := E.domRestrict θ
  have hψ_eq_target :
      ψ = (fun x : E =>
        ‖g x - (g x₀ + L ((x : EuclideanSpace ℝ (Fin n)) -
          (x₀ : EuclideanSpace ℝ (Fin n))))‖ /
            ‖(x : EuclideanSpace ℝ (Fin n)) - (x₀ : EuclideanSpace ℝ (Fin n))‖) := by
    funext x
    simp [ψ, θ, div_eq_inv_mul, sub_eq_add_neg, add_assoc, add_comm]
  constructor
  · intro hL
    refine ⟨hL.1, ?_⟩
    have hPunct : Filter.Tendsto ψ (nhdsWithin x₀ {x : E | x ≠ x₀})
        (nhds (0 : ℝ)) := by
      rw [hψ_eq_target]
      exact hL.2
    have hψx₀ : ψ x₀ = 0 := by simp [ψ, θ]
    have hPure : Filter.Tendsto ψ (pure x₀) (nhds (0 : ℝ)) := by
      simpa [hψx₀] using (tendsto_pure_nhds ψ x₀)
    have hSetNe : ({x : E | x ≠ x₀} : Set E) = ({x₀}ᶜ : Set E) := by
      ext x
      simp
    have hPunctCompl : Filter.Tendsto ψ (nhdsWithin x₀ ({x₀}ᶜ : Set E))
        (nhds (0 : ℝ)) := by
      simpa [hSetNe] using hPunct
    have hSubtype : Filter.Tendsto ψ (nhds x₀) (nhds (0 : ℝ)) := by
      have hSup := hPure.sup hPunctCompl
      simpa [pure_sup_nhdsNE] using hSup
    have hAmbient : Filter.Tendsto θ
        (nhdsWithin (x₀ : EuclideanSpace ℝ (Fin n)) E) (nhds (0 : ℝ)) :=
      (tendsto_nhdsWithin_iff_subtype (s := E) (h := x₀.property)
        θ (nhds (0 : ℝ))).2 hSubtype
    rw [hasFDerivWithinAt_iff_tendsto]
    simpa [θ] using hAmbient
  · rintro ⟨hlimit, hDeriv⟩
    refine ⟨hlimit, ?_⟩
    have hAmbient : Filter.Tendsto θ
        (nhdsWithin (x₀ : EuclideanSpace ℝ (Fin n)) E) (nhds (0 : ℝ)) := by
      simpa [θ] using (hasFDerivWithinAt_iff_tendsto.mp hDeriv)
    have hSubtype : Filter.Tendsto ψ (nhds x₀) (nhds (0 : ℝ)) :=
      (tendsto_nhdsWithin_iff_subtype (s := E) (h := x₀.property)
        θ (nhds (0 : ℝ))).1 hAmbient
    have hPunct := hSubtype.mono_left
      (nhdsWithin_le_nhds (s := {x : E | x ≠ x₀}))
    rw [hψ_eq_target] at hPunct
    exact hPunct

/-- Two algebraic linear maps satisfying the subtype derivative condition at an
interior point of a Euclidean domain are equal. -/
theorem derivativeInSeveralVariables_unique
    (n m : ℕ)
    (E : Set (EuclideanSpace ℝ (Fin n)))
    (f : E → EuclideanSpace ℝ (Fin m))
    (x₀ : E)
    (hinterior : (x₀ : EuclideanSpace ℝ (Fin n)) ∈ interior E)
    (L₁ L₂ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (hL₁ : HasDerivativeInSeveralVariablesAt n m E f x₀ L₁)
    (hL₂ : HasDerivativeInSeveralVariablesAt n m E f x₀ L₂) :
    L₁ = L₂ := by
  classical
  let fExt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
    fun x => if hx : x ∈ E then f ⟨x, hx⟩ else f x₀
  have hfExt : (fun x : E => fExt x) = f := by
    funext x
    simp [fExt]
  have hFDeriv₁ :
      HasFDerivWithinAt
        fExt
        (LinearMap.toContinuousLinearMap L₁)
        E
        (x₀ : EuclideanSpace ℝ (Fin n)) :=
    ((hasDerivativeInSeveralVariablesAt_iff_hasFDerivWithinAt n m E fExt x₀ L₁).mp
      (by simpa only [hfExt] using hL₁)).2
  have hFDeriv₂ :
      HasFDerivWithinAt
        fExt
        (LinearMap.toContinuousLinearMap L₂)
        E
        (x₀ : EuclideanSpace ℝ (Fin n)) :=
    ((hasDerivativeInSeveralVariablesAt_iff_hasFDerivWithinAt n m E fExt x₀ L₂).mp
      (by simpa only [hfExt] using hL₂)).2
  have hUniqueDiff :
      UniqueDiffWithinAt
        ℝ
        E
        (x₀ : EuclideanSpace ℝ (Fin n)) :=
    uniqueDiffWithinAt_of_mem_nhds (mem_interior_iff_mem_nhds.mp hinterior)
  have hEqCLM :
      LinearMap.toContinuousLinearMap L₁ =
        LinearMap.toContinuousLinearMap L₂ :=
    hUniqueDiff.eq hFDeriv₁ hFDeriv₂
  ext v i
  exact congrArg
    (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) => (T v) i)
    hEqCLM

open Classical

/-- Canonical extension of `f : E → ℝ` to `ℝ`, taking value `0` off `E`. -/
noncomputable def SubtypeExtension (E : Set ℝ) (f : E → ℝ) : ℝ → ℝ :=
  fun x => if hx : x ∈ E then f ⟨x, hx⟩ else 0

/-- The first derivative `f' : E → ℝ`, defined by the within-set derivative on `E`. -/
noncomputable def FirstDerivativeSub (E : Set ℝ) (f : E → ℝ) : E → ℝ :=
  fun x => derivWithin (SubtypeExtension E f) E x

/-- Iterated derivatives on `E`: `f^(0)=f` and `f^(n+1)` is the first derivative of `f^(n)`. -/
noncomputable def IteratedDerivativeSub (E : Set ℝ) (f : E → ℝ) : ℕ → E → ℝ
  | 0 => f
  | n + 1 => FirstDerivativeSub E (IteratedDerivativeSub E f n)

/-- A function `f : E → ℝ` is once differentiable on `E` when it is differentiable within `E` at every point of `E`. -/
def IsOnceDifferentiableSub (E : Set ℝ) (f : E → ℝ) : Prop :=
  ∀ x : E, DifferentiableWithinAt ℝ (SubtypeExtension E f) E (x : ℝ)

/-- A set of real numbers has no isolated points if each of its points lies in the
closure of the set with that point removed. -/
def Real.HasNoIsolatedPoints (E : Set ℝ) : Prop :=
  ∀ x ∈ E, x ∈ closure (E \ {x})

/-- A real set is preperfect exactly when it has no isolated points. -/
theorem Real.preperfect_iff_hasNoIsolatedPoints (E : Set ℝ) :
    Preperfect E ↔ Real.HasNoIsolatedPoints E := by
  constructor
  · intro h x hx
    exact mem_closure_iff_clusterPt.2 (accPt_principal_iff_clusterPt.1 (h x hx))
  · intro h x hx
    exact accPt_principal_iff_clusterPt.2 (mem_closure_iff_clusterPt.1 (h x hx))

/-- A function on a real set is differentiable to order `k` when every point of the set lies in the closure of its punctured domain and its first `k` recursive subtype derivatives are once differentiable. The closure condition is required even at order zero. -/
def IsKTimesDifferentiableSub (E : Set ℝ) (f : E → ℝ) : ℕ → Prop :=
  fun k =>
    Real.HasNoIsolatedPoints E ∧
      Nat.rec (motive := fun _ => Prop) True
        (fun n ih => IsOnceDifferentiableSub E (IteratedDerivativeSub E f n) ∧ ih) k

/-- A function on `E` is smooth when it is `k`-times differentiable for every `k : ℕ`. -/
def IsSmoothSub (E : Set ℝ) (f : E → ℝ) : Prop :=
  ∀ k : ℕ, IsKTimesDifferentiableSub E f k

/-- The zero extension agrees with the subtype function at each point of its domain. -/
@[simp] theorem SubtypeExtension_apply_mem (E : Set ℝ) (f : E → ℝ)
    (x : ℝ) (hx : x ∈ E) : SubtypeExtension E f x = f ⟨x, hx⟩ := by
  simp [SubtypeExtension, hx]

/-- The zero extension vanishes outside its domain. -/
@[simp] theorem SubtypeExtension_apply_not_mem (E : Set ℝ) (f : E → ℝ)
    (x : ℝ) (hx : x ∉ E) : SubtypeExtension E f x = 0 := by
  simp [SubtypeExtension, hx]

/-- The zeroth recursive subtype derivative is the original function. -/
@[simp] theorem IteratedDerivativeSub_zero (E : Set ℝ) (f : E → ℝ) :
    IteratedDerivativeSub E f 0 = f := rfl

/-- The successor recursive subtype derivative is the first derivative of the preceding stage. -/
theorem IteratedDerivativeSub_succ (E : Set ℝ) (f : E → ℝ) (n : ℕ) :
    IteratedDerivativeSub E f (n + 1) = FirstDerivativeSub E (IteratedDerivativeSub E f n) := rfl

/-- Every recursive subtype derivative agrees on its domain with the corresponding iterated within-set derivative of the zero extension. -/
lemma iteratedDerivativeSub_eq_iteratedDerivWithin
    (E : Set ℝ) (f : E → ℝ) :
    ∀ k x (hx : x ∈ E),
      IteratedDerivativeSub E f k ⟨x, hx⟩ =
        iteratedDerivWithin k (SubtypeExtension E f) E x := by
  intro k
  induction k with
  | zero =>
      intro x hx
      simp [IteratedDerivativeSub, iteratedDerivWithin_zero, SubtypeExtension, hx]
  | succ k ih =>
      intro x hx
      have hEqOn :
          Set.EqOn
            (SubtypeExtension E (IteratedDerivativeSub E f k))
            (iteratedDerivWithin k (SubtypeExtension E f) E)
            E := by
        intro y hy
        have hyEq := ih y hy
        simpa [SubtypeExtension, hy] using hyEq
      have hEqAt :
          (SubtypeExtension E (IteratedDerivativeSub E f k)) x =
            iteratedDerivWithin k (SubtypeExtension E f) E x := by
        have hxEq := ih x hx
        simpa [SubtypeExtension, hx] using hxEq
      calc
        IteratedDerivativeSub E f (k + 1) ⟨x, hx⟩
            = derivWithin (SubtypeExtension E (IteratedDerivativeSub E f k)) E x := by
                rfl
        _ = derivWithin (iteratedDerivWithin k (SubtypeExtension E f) E) E x := by
              exact derivWithin_congr hEqOn hEqAt
        _ = iteratedDerivWithin (k + 1) (SubtypeExtension E f) E x := by
              rw [iteratedDerivWithin_succ]

/-- If the zero extension is smooth on a set with unique within-set derivatives, every recursive subtype derivative is once differentiable. -/
lemma isOnceDifferentiableSub_iteratedDerivativeSub_of_contDiffOn
    {E : Set ℝ} (f : E → ℝ)
    (hcont : ContDiffOn ℝ ⊤ (SubtypeExtension E f) E)
    (hunique : UniqueDiffOn ℝ E) :
    ∀ n : ℕ, IsOnceDifferentiableSub E (IteratedDerivativeSub E f n) := by
  intro n x
  have hDiff :
      DifferentiableWithinAt ℝ (iteratedDerivWithin n (SubtypeExtension E f) E) E x := by
    exact (hcont.differentiableOn_iteratedDerivWithin
      (by simpa using (WithTop.coe_lt_top : ((n : ℕ∞) : WithTop ℕ∞) < ⊤)) hunique) x x.property
  have hEqOn :
      Set.EqOn
        (SubtypeExtension E (IteratedDerivativeSub E f n))
        (iteratedDerivWithin n (SubtypeExtension E f) E)
        E := by
    intro y hy
    have hyEq := iteratedDerivativeSub_eq_iteratedDerivWithin E f n y hy
    simpa [SubtypeExtension, hy] using hyEq
  have hEqAt :
      (SubtypeExtension E (IteratedDerivativeSub E f n)) x =
        iteratedDerivWithin n (SubtypeExtension E f) E x := by
    have hxEq := iteratedDerivativeSub_eq_iteratedDerivWithin E f n x x.property
    simpa [SubtypeExtension, x.property] using hxEq
  exact hDiff.congr hEqOn hEqAt

/-- If every point of a real set is in the closure of its punctured domain and every recursive subtype derivative is once differentiable, the function is differentiable to every finite order. -/
lemma isKTimesDifferentiableSub_of_allOnceDifferentiable
    {E : Set ℝ} (f : E → ℝ) (hNoIso : Real.HasNoIsolatedPoints E)
    (hOnce : ∀ n : ℕ, IsOnceDifferentiableSub E (IteratedDerivativeSub E f n)) :
    ∀ k : ℕ, IsKTimesDifferentiableSub E f k := by
  intro k
  refine ⟨hNoIso, ?_⟩
  induction k with
  | zero =>
      simp [IsKTimesDifferentiableSub]
  | succ k ih =>
      simpa [IsKTimesDifferentiableSub] using And.intro (hOnce k) ih

/-- every open subset of `ℝ` has no isolated points. -/
lemma IsOpen.real_hasNoIsolatedPoints
    {E : Set ℝ} (hE : IsOpen E) : Real.HasNoIsolatedPoints E := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  rcases (Metric.isOpen_iff.1 hE) x hx with ⟨δ, hδ, hδE⟩
  let t : ℝ := min (ε / 2) (δ / 2)
  have ht : 0 < t := by
    unfold t
    refine lt_min ?_ ?_
    · linarith
    · linarith
  have hxt_mem_ball : x + t ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    have htδ : t < δ := by
      have hle : t ≤ δ / 2 := by
        unfold t
        exact min_le_right _ _
      linarith
    have habs : |(x + t) - x| < δ := by
      simpa [sub_eq_add_neg, add_assoc, abs_of_nonneg (le_of_lt ht)] using htδ
    simpa [sub_eq_add_neg, add_assoc] using habs
  have hxt_mem : x + t ∈ E := hδE hxt_mem_ball
  have hxt_ne : x + t ≠ x := by
    linarith
  have hxt_not_mem_singleton : x + t ∉ ({x} : Set ℝ) := by
    simpa [Set.mem_singleton_iff] using hxt_ne
  have hxt_mem_diff : x + t ∈ E \ {x} := ⟨hxt_mem, hxt_not_mem_singleton⟩
  refine ⟨x + t, ?_, ?_⟩
  · exact hxt_mem_diff
  · have hdist : dist x (x + t) = t := by
      rw [Real.dist_eq]
      calc
        |x - (x + t)| = |-t| := by ring_nf
        _ = |t| := by rw [abs_neg]
        _ = t := by exact abs_of_nonneg (le_of_lt ht)
    rw [hdist]
    have hle : t ≤ ε / 2 := by
      unfold t
      exact min_le_left _ _
    linarith

/-- local interval and ambient set are eventually equal at the center. -/
lemma centeredIoo_eventuallyEq_of_subset
    {E : Set ℝ} {a r : ℝ} (hr : 0 < r)
    (hI : Set.Ioo (a - r) (a + r) ⊆ E) :
    Set.Ioo (a - r) (a + r) =ᶠ[nhds a] E := by
  have hIooNhds : Set.Ioo (a - r) (a + r) ∈ nhds a := by
    exact Ioo_mem_nhds (by linarith) (by linarith)
  refine Filter.eventuallyEq_iff_exists_mem.2 ?_
  refine ⟨Set.Ioo (a - r) (a + r), hIooNhds, ?_⟩
  intro x hx
  have hxE : x ∈ E := hI hx
  exact propext (Iff.intro (fun _ => hxE) (fun _ => hx))

/-- iterated derivatives within eventually equal sets agree at the center. -/
lemma iteratedDerivWithin_congr_set
    {g : ℝ → ℝ} {a : ℝ} {s t : Set ℝ}
    (hst : s =ᶠ[nhds a] t) :
    ∀ k : ℕ, iteratedDerivWithin k g s a = iteratedDerivWithin k g t a := by
  intro k
  calc
    iteratedDerivWithin k g s a
        = (iteratedFDerivWithin ℝ k g s a : (Fin k → ℝ) → ℝ) (fun _ : Fin k => (1 : ℝ)) := by
            rw [iteratedDerivWithin_eq_iteratedFDerivWithin]
    _ = (iteratedFDerivWithin ℝ k g t a : (Fin k → ℝ) → ℝ) (fun _ : Fin k => (1 : ℝ)) := by
          rw [iteratedFDerivWithin_congr_set hst k]
    _ = iteratedDerivWithin k g t a := by
          rw [iteratedDerivWithin_eq_iteratedFDerivWithin]

/-- identify ambient and interval iterated subtype derivatives at the center. -/
lemma iteratedDerivativeSub_eq_centeredIoo_at_center
    {E : Set ℝ} (f : E → ℝ) (a : E) {r : ℝ} (hr : 0 < r)
    (hI : Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) ⊆ E)
    (haI : (a : ℝ) ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)) :
    ∀ k : ℕ,
      IteratedDerivativeSub E f k a =
        IteratedDerivativeSub
          (Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r))
          (fun x : Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) => f ⟨x, hI x.property⟩)
          k
          ⟨(a : ℝ), haI⟩ := by
  intro k
  let I : Set ℝ := Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)
  have hI_mem_of_mem_I :
      ∀ {x : ℝ}, x ∈ I → x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) := by
    intro x hx
    simpa [I] using hx
  let fI : I → ℝ := fun x => f ⟨x, hI (hI_mem_of_mem_I x.property)⟩
  have hEventually : E =ᶠ[nhds (a : ℝ)] I :=
    (centeredIoo_eventuallyEq_of_subset hr hI).symm
  have haI' : (a : ℝ) ∈ I := by
    simpa [I] using haI
  have hEqOnI :
      Set.EqOn
        (SubtypeExtension E f)
        (SubtypeExtension I fI)
        I := by
    intro x hx
    have hxIoo : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) := hI_mem_of_mem_I hx
    have hxE : x ∈ E := hI hxIoo
    simp [SubtypeExtension, fI, I, hx, hxE, hxIoo]
  have hSetChange :
      iteratedDerivWithin k (SubtypeExtension E f) E (a : ℝ) =
        iteratedDerivWithin k (SubtypeExtension E f) I (a : ℝ) :=
    iteratedDerivWithin_congr_set
      (g := SubtypeExtension E f) (a := (a : ℝ)) (s := E) (t := I) hEventually k
  have hCongrAt :
      iteratedDerivWithin k (SubtypeExtension E f) I (a : ℝ) =
        iteratedDerivWithin k (SubtypeExtension I fI) I (a : ℝ) := by
    exact (iteratedDerivWithin_congr (n := k) hEqOnI) haI'
  have hSubE :
      IteratedDerivativeSub E f k a =
        iteratedDerivWithin k (SubtypeExtension E f) E (a : ℝ) := by
    simpa using
      (iteratedDerivativeSub_eq_iteratedDerivWithin
        E f k (a : ℝ) a.property)
  have hSubI :
      IteratedDerivativeSub I fI k ⟨(a : ℝ), haI'⟩ =
        iteratedDerivWithin k (SubtypeExtension I fI) I (a : ℝ) := by
    simpa using
      (iteratedDerivativeSub_eq_iteratedDerivWithin
        I fI k (a : ℝ) haI')
  calc
    IteratedDerivativeSub E f k a
        = iteratedDerivWithin k (SubtypeExtension E f) E (a : ℝ) := hSubE
    _ = iteratedDerivWithin k (SubtypeExtension E f) I (a : ℝ) := hSetChange
    _ = iteratedDerivWithin k (SubtypeExtension I fI) I (a : ℝ) := hCongrAt
    _ = IteratedDerivativeSub I fI k ⟨(a : ℝ), haI'⟩ := hSubI.symm

/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Coordinate partial derivatives and implicit differentiation

For a real-valued function on Euclidean space, coordinate partials are
derivatives along coordinate lines. Ordered second partials are obtained by
repeating this operation. The module relates these derivatives to Fréchet
derivative evaluations and gives first and second derivatives along an affine
line as sums involving the coordinate partials and the line direction.

For differentiation within sets, the partials are evaluations of the within
Fréchet derivative on coordinate vectors. Differentiating a scalar constraint
along a differentiable graph gives a coordinate identity and, where the last
partial of the constraint is nonzero, the usual negative-ratio formula for a
graph partial.
-/

@[expose] public section

namespace ReasLib

/-- The partial derivative of `F` at `x` in coordinate `i` is the one-variable derivative
obtained by replacing the `i`-th coordinate of `x` and fixing every other coordinate. -/
noncomputable def coordinatePartialDeriv {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) : EuclideanSpace ℝ (Fin d) → ℝ :=
  fun x ↦ deriv (fun t ↦ F (x + EuclideanSpace.single i (t - x i))) (x i)

/-- The coordinate-direction derivative of a real scalar function within a set, defined
by evaluating the within Fréchet derivative on the corresponding coordinate vector. -/
noncomputable def partialDerivWithin {n : ℕ} (f : (Fin n → ℝ) → ℝ) (s : Set (Fin n → ℝ))
    (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (fderivWithin ℝ f s x) (Pi.single i 1)

/-- A coordinate within-partial is the within Fréchet derivative applied to a basis vector. -/
theorem partialDerivWithin_eq_fderivWithin_apply {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (s : Set (Fin n → ℝ)) (x : Fin n → ℝ) (i : Fin n) :
    partialDerivWithin f s x i = fderivWithin ℝ f s x (Pi.single i 1) :=
  rfl

/-- On the whole space a coordinate within-partial is an ambient derivative evaluation. -/
theorem partialDerivWithin_univ {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    partialDerivWithin f Set.univ x i = fderiv ℝ f x (Pi.single i 1) := by
  simp [partialDerivWithin, fderivWithin_univ]

/-- The continuous linear map appending the within derivative of a scalar function
to a vector of free coordinates. -/
noncomputable def snocGraphDerivWithin
    {m : ℕ}
    (g : (Fin m → ℝ) → ℝ)
    (V : Set (Fin m → ℝ))
    (x : Fin m → ℝ) :
    (Fin m → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
  ContinuousLinearMap.pi (fun i : Fin (m + 1) =>
    Fin.lastCases (fderivWithin ℝ g V x) (fun k : Fin m => ContinuousLinearMap.proj k) i)

/-- The graph derivative map appends the within derivative evaluated on its argument. -/
theorem snocGraphDerivWithin_apply {m : ℕ} (g : (Fin m → ℝ) → ℝ)
    (V : Set (Fin m → ℝ)) (x v : Fin m → ℝ) :
    snocGraphDerivWithin g V x v = Fin.snoc v (fderivWithin ℝ g V x v) := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [snocGraphDerivWithin]
  · intro k
    simp [snocGraphDerivWithin]

/-- The within derivative of composition with a finite-coordinate graph is the
composition of the within derivative with the graph derivative map. -/
lemma hasFDerivWithinAt_comp_snocGraph
    {m : ℕ}
    {U : Set (Fin (m + 1) → ℝ)}
    {V : Set (Fin m → ℝ)}
    {f : (Fin (m + 1) → ℝ) → ℝ}
    {g : (Fin m → ℝ) → ℝ}
    {x : Fin m → ℝ}
    (hx : x ∈ V)
    (hf : DifferentiableOn ℝ f U)
    (hg : DifferentiableOn ℝ g V)
    (hgraph : ∀ z ∈ V, Fin.snoc z (g z) ∈ U) :
    HasFDerivWithinAt (fun z : Fin m → ℝ => f (Fin.snoc z (g z)))
      ((fderivWithin ℝ f U (Fin.snoc x (g x))).comp (snocGraphDerivWithin g V x)) V x := by
  have hfDiffWithin : DifferentiableWithinAt ℝ f U (Fin.snoc x (g x)) := by
    exact hf (Fin.snoc x (g x)) (hgraph x hx)
  have hDerivF :
      HasFDerivWithinAt f (fderivWithin ℝ f U (Fin.snoc x (g x))) U (Fin.snoc x (g x)) :=
    hfDiffWithin.hasFDerivWithinAt
  have hgDiffWithin : DifferentiableWithinAt ℝ g V x := by
    exact hg x hx
  have hDerivSnoc :
      HasFDerivWithinAt (fun z : Fin m → ℝ => Fin.snoc z (g z))
        (snocGraphDerivWithin g V x) V x := by
    refine hasFDerivWithinAt_pi.2 ?_
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa [snocGraphDerivWithin] using hgDiffWithin.hasFDerivWithinAt
    · intro k
      simpa [snocGraphDerivWithin, Fin.snoc_castSucc] using
        (hasFDerivWithinAt_apply (i := k) (f := x) (s' := V))
  have hMapsto : Set.MapsTo (fun z : Fin m → ℝ => Fin.snoc z (g z)) V U := by
    intro z hz
    exact hgraph z hz
  exact hDerivF.comp x hDerivSnoc hMapsto

/-- On a coordinate basis vector the graph derivative map appends the corresponding
coordinate within-partial. -/
lemma snocGraphDerivWithin_apply_basis
    {m : ℕ}
    {V : Set (Fin m → ℝ)}
    {g : (Fin m → ℝ) → ℝ}
    {x : Fin m → ℝ}
    (j : Fin m) :
    snocGraphDerivWithin g V x (Pi.single j (1 : ℝ)) =
      Fin.snoc (Pi.single j (1 : ℝ)) (partialDerivWithin g V x j) := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [snocGraphDerivWithin, partialDerivWithin]
  · intro k
    simp [snocGraphDerivWithin]

/-- Appending a coordinate within-partial to a basis vector decomposes into the
corresponding free-coordinate vector and a multiple of the last-coordinate vector. -/
private lemma snoc_basis_decomposition
    {m : ℕ}
    {V : Set (Fin m → ℝ)}
    {g : (Fin m → ℝ) → ℝ}
    {x : Fin m → ℝ}
    (j : Fin m) :
    Fin.snoc (Pi.single j (1 : ℝ)) (partialDerivWithin g V x j) =
      ((Pi.single (Fin.castSucc j) (1 : ℝ) : Fin (m + 1) → ℝ)) +
        (partialDerivWithin g V x j) •
          (Pi.single (Fin.last m) (1 : ℝ) : Fin (m + 1) → ℝ) := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [Fin.snoc_last, Fin.castSucc_ne_last]
  · intro k
    by_cases hk : k = j
    · subst hk
      simp [Fin.snoc_castSucc, Fin.castSucc_ne_last]
    · have hkCast : (Fin.castSucc k : Fin (m + 1)) ≠ Fin.castSucc j := by
        exact (Fin.castSucc_injective m).ne hk
      simp [Fin.snoc_castSucc, hk, hkCast, Fin.castSucc_ne_last]

/-- A differentiable graph satisfying a zero constraint obeys the coordinate chain-rule
identity on its open parameter domain, without any nonvanishing hypothesis. -/
lemma partialDerivWithin_implicit_constraint
    {m : ℕ}
    {U : Set (Fin (m + 1) → ℝ)}
    {V : Set (Fin m → ℝ)}
    {f : (Fin (m + 1) → ℝ) → ℝ}
    {g : (Fin m → ℝ) → ℝ}
    (hVopen : IsOpen V)
    (hf : DifferentiableOn ℝ f U)
    (hg : DifferentiableOn ℝ g V)
    (hgraph : ∀ z ∈ V, Fin.snoc z (g z) ∈ U)
    (hconstraint : ∀ z ∈ V, f (Fin.snoc z (g z)) = 0)
    (j : Fin m)
    (x : Fin m → ℝ)
    (hx : x ∈ V) :
    partialDerivWithin f U (Fin.snoc x (g x)) (Fin.castSucc j) +
        partialDerivWithin f U (Fin.snoc x (g x)) (Fin.last m) * partialDerivWithin g V x j =
      0 := by
  have hDerivComp :
      HasFDerivWithinAt (fun z : Fin m → ℝ => f (Fin.snoc z (g z)))
        ((fderivWithin ℝ f U (Fin.snoc x (g x))).comp (snocGraphDerivWithin g V x)) V x :=
    hasFDerivWithinAt_comp_snocGraph hx hf hg hgraph
  have hConstraintEvent :
      (fun z : Fin m → ℝ => f (Fin.snoc z (g z))) =ᶠ[nhdsWithin x V] (fun _ => (0 : ℝ)) :=
    (show Set.EqOn (fun z => f (Fin.snoc z (g z))) (fun _ => (0 : ℝ)) V from
      hconstraint).eventuallyEq_of_mem self_mem_nhdsWithin
  have hDerivZeroConst :
      HasFDerivWithinAt (fun _ : Fin m → ℝ => (0 : ℝ)) (0 : (Fin m → ℝ) →L[ℝ] ℝ) V x := by
    simpa using (hasFDerivWithinAt_const (c := (0 : ℝ)) (x := x) (s := V))
  have hDerivZero :
      HasFDerivWithinAt (fun z : Fin m → ℝ => f (Fin.snoc z (g z)))
        (0 : (Fin m → ℝ) →L[ℝ] ℝ) V x := by
    exact hDerivZeroConst.congr_of_eventuallyEq hConstraintEvent (by simpa [hconstraint x hx])
  have hDerivCompEq :
      fderivWithin ℝ (fun z : Fin m → ℝ => f (Fin.snoc z (g z))) V x =
        (fderivWithin ℝ f U (Fin.snoc x (g x))).comp (snocGraphDerivWithin g V x) :=
    hDerivComp.fderivWithin (hVopen.uniqueDiffWithinAt hx)
  have hDerivZeroEq :
      fderivWithin ℝ (fun z : Fin m → ℝ => f (Fin.snoc z (g z))) V x =
        (0 : (Fin m → ℝ) →L[ℝ] ℝ) :=
    hDerivZero.fderivWithin (hVopen.uniqueDiffWithinAt hx)
  have hCompEqZero :
      (fderivWithin ℝ f U (Fin.snoc x (g x))).comp (snocGraphDerivWithin g V x) =
        (0 : (Fin m → ℝ) →L[ℝ] ℝ) := by
    exact hDerivCompEq.symm.trans hDerivZeroEq
  have hEvalComp :
      ((fderivWithin ℝ f U (Fin.snoc x (g x))).comp (snocGraphDerivWithin g V x))
          (Pi.single j (1 : ℝ)) =
        0 := by
    simpa using congrArg (fun L : (Fin m → ℝ) →L[ℝ] ℝ => L (Pi.single j (1 : ℝ))) hCompEqZero
  have hDGxApply :
      snocGraphDerivWithin g V x (Pi.single j (1 : ℝ)) =
        Fin.snoc (Pi.single j (1 : ℝ)) (partialDerivWithin g V x j) :=
    snocGraphDerivWithin_apply_basis j
  have hEvalSnoc :
      (fderivWithin ℝ f U (Fin.snoc x (g x)))
          (Fin.snoc (Pi.single j (1 : ℝ)) (partialDerivWithin g V x j)) =
        0 := by
    simpa [ContinuousLinearMap.comp_apply, hDGxApply] using hEvalComp
  have hSnocDecomp :
      Fin.snoc (Pi.single j (1 : ℝ)) (partialDerivWithin g V x j) =
        ((Pi.single (Fin.castSucc j) (1 : ℝ) : Fin (m + 1) → ℝ)) +
          (partialDerivWithin g V x j) •
            (Pi.single (Fin.last m) (1 : ℝ) : Fin (m + 1) → ℝ) :=
    snoc_basis_decomposition j
  have hEvalDecomp :
      (fderivWithin ℝ f U (Fin.snoc x (g x)))
          (((Pi.single (Fin.castSucc j) (1 : ℝ) : Fin (m + 1) → ℝ)) +
            (partialDerivWithin g V x j) •
              (Pi.single (Fin.last m) (1 : ℝ) : Fin (m + 1) → ℝ)) =
        0 := by
    simpa [hSnocDecomp] using hEvalSnoc
  simpa [partialDerivWithin, map_add, map_smul, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
    using hEvalDecomp

/-- Suppose a differentiable graph over an open parameter set lies in the domain of
a differentiable scalar function and satisfies its zero constraint. The coordinate derivatives
satisfy the chain-rule identity, and at every point where the last within-partial is nonzero,
the graph partial equals the negative ratio of the corresponding constraint partials. -/
theorem implicitDifferentiationForImplicitConstraint
    (m : ℕ)
    (U : Set (Fin (m + 1) → ℝ))
    (f : (Fin (m + 1) → ℝ) → ℝ)
    (V : Set (Fin m → ℝ))
    (g : (Fin m → ℝ) → ℝ)
    (hf : DifferentiableOn ℝ f U)
    (hVopen : IsOpen V)
    (hg : DifferentiableOn ℝ g V)
    (hgraph : ∀ x ∈ V, Fin.snoc x (g x) ∈ U)
    (hconstraint : ∀ x ∈ V, f (Fin.snoc x (g x)) = 0) :
    (∀ j : Fin m, ∀ x ∈ V,
      partialDerivWithin f U (Fin.snoc x (g x)) (Fin.castSucc j) +
          partialDerivWithin f U (Fin.snoc x (g x)) (Fin.last m) *
            partialDerivWithin g V x j =
        0) ∧
      ∀ j : Fin m, ∀ x ∈ V,
        partialDerivWithin f U (Fin.snoc x (g x)) (Fin.last m) ≠ 0 →
          partialDerivWithin g V x j =
            -(partialDerivWithin f U (Fin.snoc x (g x)) (Fin.castSucc j)) /
              partialDerivWithin f U (Fin.snoc x (g x)) (Fin.last m) := by
  constructor
  · intro j x hx
    exact partialDerivWithin_implicit_constraint hVopen hf hg hgraph hconstraint j x hx
  · intro j x hx hDenom
    have hLinear :
        partialDerivWithin f U (Fin.snoc x (g x)) (Fin.castSucc j) +
            partialDerivWithin f U (Fin.snoc x (g x)) (Fin.last m) * partialDerivWithin g V x j =
          0 :=
      partialDerivWithin_implicit_constraint hVopen hf hg hgraph hconstraint j x hx
    have hMul :
        partialDerivWithin f U (Fin.snoc x (g x)) (Fin.last m) *
            partialDerivWithin g V x j =
          -partialDerivWithin f U (Fin.snoc x (g x)) (Fin.castSucc j) := by
      linarith [hLinear]
    apply (eq_div_iff hDenom).2
    calc
      partialDerivWithin g V x j * partialDerivWithin f U (Fin.snoc x (g x)) (Fin.last m)
          = partialDerivWithin f U (Fin.snoc x (g x)) (Fin.last m) *
              partialDerivWithin g V x j := by ring
      _ = -partialDerivWithin f U (Fin.snoc x (g x)) (Fin.castSucc j) := hMul

section

variable {d : ℕ}

/-- Evaluating `(coordinatePartialDeriv F i)` at `x` gives the one-variable derivative along the `i`-th
coordinate line through `x`. -/
theorem partialDeriv_def
    (F : (EuclideanSpace ℝ (Fin d)) → ℝ) (i : Fin d) (x : (EuclideanSpace ℝ (Fin d))) :
    (coordinatePartialDeriv F i) x =
      deriv (fun t ↦ F (x + EuclideanSpace.single i (t - x i))) (x i) := rfl

/-- The mixed second partial derivative `∂ⱼ∂ᵢF` computed by iterating coordinate derivatives. -/
noncomputable def secondPartialDeriv
    (F : (EuclideanSpace ℝ (Fin d)) → ℝ) (i j : Fin d) : (EuclideanSpace ℝ (Fin d)) → ℝ :=
  coordinatePartialDeriv (coordinatePartialDeriv F i) j

/-- Evaluating `(secondPartialDeriv F i j)` at `x` gives the iterated coordinate derivative
`∂ⱼ∂ᵢF(x)`. -/
theorem secondPartialDeriv_def
    (F : (EuclideanSpace ℝ (Fin d)) → ℝ) (i j : Fin d) (x : (EuclideanSpace ℝ (Fin d))) :
    (secondPartialDeriv F i j) x =
      deriv (fun t ↦ (coordinatePartialDeriv F i) (x + EuclideanSpace.single j (t - x j))) (x j) := rfl

/-- A point on the `i`-th coordinate line through `x` really has
`i`-th coordinate `t`. -/
private theorem point_on_coordinateLine_apply
    (x : (EuclideanSpace ℝ (Fin d))) (i : Fin d) (t : ℝ) :
    (x + EuclideanSpace.single i (t - x i)) i = t := by
  -- Evaluating the coordinate-line point at `i` collapses the inserted displacement.
  simp

/-- Moving twice along the same coordinate line is the same as moving
directly to the final point. -/
private theorem coordinateLine_compose_self
    (x : (EuclideanSpace ℝ (Fin d))) (i : Fin d) (t u : ℝ) :
    x + EuclideanSpace.single i (t - x i) +
        EuclideanSpace.single i (u - (x + EuclideanSpace.single i (t - x i)) i) =
      x + EuclideanSpace.single i (u - x i) := by
  -- Compare coordinates: only the `i`-th coordinate changes, and there the increments add.
  ext j
  by_cases h : j = i
  · subst h
    simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  · simp [h]

/-- The coordinate partial derivative `coordinatePartialDeriv F i` is the Fréchet
derivative of `F` applied to the `i`-th basis vector. -/
theorem partialDeriv_eq_fderiv_apply
    (F : (EuclideanSpace ℝ (Fin d)) → ℝ) (hF : Differentiable ℝ F) (i : Fin d) :
    coordinatePartialDeriv F i = fun x ↦ (fderiv ℝ F x) (EuclideanSpace.single i (1 : ℝ)) := by
  funext x
  let e : (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.single i (1 : ℝ)
  let g : ℝ → ℝ := fun s ↦ F (x + s • e)
  have hg :
      (fun t ↦ F (x + EuclideanSpace.single i (t - x i))) =
        fun t ↦ g (t - x i) := by
    -- Recenter the coordinate derivative around the origin on the `i`-th axis.
    funext t
    have haxis :
        x + EuclideanSpace.single i (t - x i) = x + (t - x i) • e := by
      ext j
      by_cases h : j = i
      · subst h
        simp [e, sub_eq_add_neg]
      · simp [e, h]
    simpa [g] using congrArg F haxis
  have hline : deriv g 0 = (fderiv ℝ F x) e := by
    -- The shifted axis curve is exactly the line derivative of `F` at `x` in direction `e_i`.
    simpa [g, e, lineDeriv] using
      ((hF x).lineDeriv_eq_fderiv (v := e))
  -- Shift the derivative back from `x i` to `0` and apply the line-derivative formula.
  rw [partialDeriv_def, hg, deriv_comp_sub_const]
  simpa [e] using hline

/-- The mixed coordinate derivative `secondPartialDeriv F i j` is the Fréchet
derivative of `coordinatePartialDeriv F i` applied to the `j`-th basis vector. -/
theorem secondPartialDeriv_eq_fderiv_apply
    (F : (EuclideanSpace ℝ (Fin d)) → ℝ) (i j : Fin d) (hFi : Differentiable ℝ (coordinatePartialDeriv F i)) :
    secondPartialDeriv F i j = fun x ↦ (fderiv ℝ (coordinatePartialDeriv F i) x) (EuclideanSpace.single j (1 : ℝ)) := by
  exact partialDeriv_eq_fderiv_apply (coordinatePartialDeriv F i) hFi j

/-- A `C²` map has differentiable coordinate partial derivatives. -/
private theorem differentiable_partialDeriv
    (F : (EuclideanSpace ℝ (Fin d)) → ℝ) (hf : ContDiff ℝ 2 F) (i : Fin d) :
    Differentiable ℝ (coordinatePartialDeriv F i) := by
  let ei : (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.single i (1 : ℝ)
  -- Proof comment: rewrite `coordinatePartialDeriv F i` as the Fréchet derivative of `F` applied to the basis vector
  -- `eᵢ`, then use the `C²` regularity of `F`.
  have hfd :
      ContDiff ℝ 1 (fun x ↦ (fderiv ℝ F x) ei) := by
    simpa [ei] using
      ((contDiff_succ_iff_fderiv_apply (𝕜 := ℝ) (D := (EuclideanSpace ℝ (Fin d))) (E := ℝ) (n := 1)
        (f := F)).mp hf).2.2 ei
  simpa [partialDeriv_eq_fderiv_apply F (hf.differentiable (by norm_num)) i] using
    hfd.differentiable_one

/-- The derivative of `s ↦ F (x + s • δ)` is the coordinate gradient
pairing `∑ᵢ ∂ᵢF(x + sδ) δᵢ`. -/
theorem lineDeriv_eq_sum_partialDeriv_mul
    (F : (EuclideanSpace ℝ (Fin d)) → ℝ) (hF : Differentiable ℝ F) (x δ : (EuclideanSpace ℝ (Fin d))) (s : ℝ) :
    deriv (fun u : ℝ ↦ F (x + u • δ)) s =
      ∑ i : Fin d, (coordinatePartialDeriv F i) (x + s • δ) * δ i := by
  let g : ℝ → ℝ := fun u ↦ F (x + u • δ)
  have hshift :
      deriv g s = deriv (fun u : ℝ ↦ F ((x + s • δ) + u • δ)) 0 := by
    -- Shift the line derivative to the origin so the `lineDeriv` API applies directly.
    simpa [g, add_assoc, add_left_comm, add_comm, add_smul] using
      (deriv_comp_const_add (f := g) s 0).symm
  have hline :
      deriv (fun u : ℝ ↦ F ((x + s • δ) + u • δ)) 0 =
        (fderiv ℝ F (x + s • δ)) δ := by
    -- The shifted one-variable derivative is the Fréchet derivative along the direction `δ`.
    simpa [lineDeriv] using
      ((hF (x + s • δ)).lineDeriv_eq_fderiv (v := δ))
  have hδ :
      δ = ∑ i : Fin d, δ i • EuclideanSpace.single i (1 : ℝ) := by
    -- Expand the direction vector in the standard Euclidean basis.
    simpa [EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr δ).symm
  calc
    deriv (fun u : ℝ ↦ F (x + u • δ)) s = (fderiv ℝ F (x + s • δ)) δ := by
      exact hshift.trans hline
    _ =
        (fderiv ℝ F (x + s • δ))
          (∑ i : Fin d, δ i • EuclideanSpace.single i (1 : ℝ)) := by
      exact congrArg (fun v : (EuclideanSpace ℝ (Fin d)) ↦ (fderiv ℝ F (x + s • δ)) v) hδ
    _ =
        ∑ i : Fin d,
          (fderiv ℝ F (x + s • δ)) (δ i • EuclideanSpace.single i (1 : ℝ)) := by
      rw [map_sum]
    _ = ∑ i : Fin d, δ i * (fderiv ℝ F (x + s • δ)) (EuclideanSpace.single i (1 : ℝ)) := by
      simp [map_smul, smul_eq_mul]
    _ = ∑ i : Fin d, (coordinatePartialDeriv F i) (x + s • δ) * δ i := by
      -- Rewrite each Fréchet derivative entry back to the corresponding coordinate derivative.
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [partialDeriv_eq_fderiv_apply F hF i]
      ring

/-- The second line derivative of `F` along `δ` is the coordinate
Hessian pairing `∑ᵢ ∑ⱼ ∂ⱼ∂ᵢF(x + sδ) δᵢ δⱼ`. -/
theorem lineSecondDeriv_eq_sum_secondPartialDeriv_mul_mul
    (F : (EuclideanSpace ℝ (Fin d)) → ℝ) (hf : ContDiff ℝ 2 F) (x δ : (EuclideanSpace ℝ (Fin d))) (s : ℝ) :
    iteratedDeriv 2 (fun u : ℝ ↦ F (x + u • δ)) s =
      ∑ i : Fin d, ∑ j : Fin d, (secondPartialDeriv F i j) (x + s • δ) * δ i * δ j := by
  have hAffine : Differentiable ℝ (fun u : ℝ ↦ x + u • δ) :=
    (differentiable_id.smul_const δ).const_add x
  have hDiffLine (i : Fin d) :
      DifferentiableAt ℝ (fun u : ℝ ↦ (coordinatePartialDeriv F i) (x + u • δ)) s := by
    -- Compose the differentiable coordinate derivative with the affine line `u ↦ x + uδ`.
    exact ((differentiable_partialDeriv F hf i).comp hAffine).differentiableAt
  have hLinePartial (i : Fin d) :
      deriv (fun u : ℝ ↦ (coordinatePartialDeriv F i) (x + u • δ)) s =
        ∑ j : Fin d, (secondPartialDeriv F i j) (x + s • δ) * δ j := by
    -- Apply the first line-derivative formula to the function `coordinatePartialDeriv F i`.
    simpa [secondPartialDeriv] using
      (lineDeriv_eq_sum_partialDeriv_mul (F := coordinatePartialDeriv F i)
        (differentiable_partialDeriv F hf i) x δ s)
  calc
    iteratedDeriv 2 (fun u : ℝ ↦ F (x + u • δ)) s =
        deriv (fun u : ℝ ↦ ∑ i : Fin d, (coordinatePartialDeriv F i) (x + u • δ) * δ i) s := by
      -- First rewrite the first line derivative into the coordinate-gradient expansion.
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      congr 1
      funext u
      exact lineDeriv_eq_sum_partialDeriv_mul F (hf.differentiable (by norm_num)) x δ u
    _ =
        ∑ i : Fin d, deriv (fun u : ℝ ↦ (coordinatePartialDeriv F i) (x + u • δ) * δ i) s := by
      -- Differentiate the finite sum termwise.
      rw [deriv_fun_sum]
      intro i hi
      exact (hDiffLine i).mul_const (δ i)
    _ =
        ∑ i : Fin d, (∑ j : Fin d, (secondPartialDeriv F i j) (x + s • δ) * δ j) * δ i := by
      -- Each summand differentiates by the already-normalized first-order formula.
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [deriv_mul_const (hDiffLine i), hLinePartial i]
    _ = ∑ i : Fin d, ∑ j : Fin d, (secondPartialDeriv F i j) (x + s • δ) * δ i * δ j := by
      -- Reassociate the scalar factors into the stated Hessian pairing.
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro j hj
      ring

/-- For `F ∈ C²(ℝᵈ)`, every Hessian entry `x ↦ secondPartialDeriv F i j x` is
continuous. -/
theorem continuous_secondPartialDeriv
    (F : (EuclideanSpace ℝ (Fin d)) → ℝ) (hf : ContDiff ℝ 2 F) (i j : Fin d) :
    Continuous (secondPartialDeriv F i j) := by
  let ei : (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.single i (1 : ℝ)
  have hpartialContDiff :
      ContDiff ℝ 1 (coordinatePartialDeriv F i) := by
    -- Rewrite `coordinatePartialDeriv F i` as the Fréchet derivative of `F` applied to the basis vector `eᵢ`.
    have hfd :
        ContDiff ℝ 1 (fun x ↦ (fderiv ℝ F x) ei) := by
      simpa [ei] using
        ((contDiff_succ_iff_fderiv_apply (𝕜 := ℝ) (D := (EuclideanSpace ℝ (Fin d))) (E := ℝ) (n := 1)
          (f := F)).mp hf).2.2 ei
    simpa [partialDeriv_eq_fderiv_apply F (hf.differentiable (by norm_num)) i] using hfd
  have happly :
      ContDiff ℝ 0 (fun x ↦ (fderiv ℝ (coordinatePartialDeriv F i) x) (EuclideanSpace.single j (1 : ℝ))) := by
    -- The Fréchet derivative of `coordinatePartialDeriv F i` applied to a fixed basis vector is continuous.
    simpa using
      ((contDiff_succ_iff_fderiv_apply (𝕜 := ℝ) (D := (EuclideanSpace ℝ (Fin d))) (E := ℝ) (n := 0)
        (f := coordinatePartialDeriv F i)).mp hpartialContDiff).2.2 (EuclideanSpace.single j (1 : ℝ))
  -- Rewriting through the second-partial/Frechet-derivative bridge yields the target continuity.
  simpa [secondPartialDeriv_eq_fderiv_apply F i j (differentiable_partialDeriv F hf i)] using
    happly.continuous

end

end ReasLib

end

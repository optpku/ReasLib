/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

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

end ReasLib

end

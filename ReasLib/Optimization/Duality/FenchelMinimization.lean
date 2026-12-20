/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import ReasLib.Data.EReal.Function
public import ReasLib.Data.EReal.Operations
public import ReasLib.Data.EReal.Reflection
public import ReasLib.Analysis.Convex.Conjugate.InnerProduct

/-!
# Fenchel duality in minimization form

For extended-real functions that exclude `−∞` from their range, the primal
objective is `f + g` and the minimizing dual objective is
`u ↦ f*(-u) + g*(u)`. For the composite objective `x ↦ f(x) + g(Lx)`, the
dual uses the adjoint of the continuous linear map `L` and has objective
`v ↦ f*(-L*v) + g*(v)`, where `L*` denotes the adjoint. In both formulations
the optimal values are infima. Their sum gives the duality gap, with a
separate zero convention when the infima are opposite infinities.
-/

@[expose] public section

open scoped InnerProductSpace

noncomputable section

universe u

namespace ERealFunction

section Primal

variable {H : Type u}

/-- The primal objective of Fenchel duality is the canonical pointwise sum `f + g`, viewed in
`EReal`. -/
def primalObjective (f g : H → Set.Ioi (⊥ : EReal)) : H → EReal :=
  (f + g).asEReal

/-- Evaluating the primal objective gives the value `f(x) + g(x)`. -/
@[simp] theorem primalObjective_apply (f g : H → Set.Ioi (⊥ : EReal)) (x : H) :
    primalObjective f g x = (f x : EReal) + (g x : EReal) :=
  rfl

/-- The canonical primal objective is the raw `EReal` pointwise sum of the two coercions. -/
@[simp] theorem primalObjective_eq_add_asEReal (f g : H → Set.Ioi (⊥ : EReal)) :
    primalObjective f g = f.asEReal + g.asEReal := by
  funext x
  simp [primalObjective]

/-- The primal optimal value `μ`, defined as the infimum of the range of the primal objective. -/
def primalOptimalValue (f g : H → Set.Ioi (⊥ : EReal)) : EReal :=
  sInf (Set.range (primalObjective f g))

/-- The primal optimal value is the infimum of the range of the canonical primal objective
`primalObjective f g`. -/
theorem primalOptimalValue_def (f g : H → Set.Ioi (⊥ : EReal)) :
    primalOptimalValue f g = sInf (Set.range (primalObjective f g)) :=
  rfl

/-- Rewriting the primal objective through the underlying `EReal` coercions recovers the raw
pointwise sum formula. -/
theorem primalOptimalValue_eq_sInf_range_add_asEReal (f g : H → Set.Ioi (⊥ : EReal)) :
    primalOptimalValue f g = sInf (Set.range (f.asEReal + g.asEReal)) := by
  rw [primalOptimalValue_def, primalObjective_eq_add_asEReal]

/-- The primal optimal value is the indexed infimum of the canonical primal objective. -/
theorem primalOptimalValue_eq_iInf_primalObjective (f g : H → Set.Ioi (⊥ : EReal)) :
    primalOptimalValue f g = ⨅ x : H, primalObjective f g x :=
  rfl

end Primal

section FenchelDuality

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The dual objective of Fenchel duality is the canonical pointwise sum
`u ↦ f^*(-u) + g^*(u)`. -/
def fenchelDualObjective (f g : H → Set.Ioi (⊥ : EReal)) : H → EReal :=
  f.asEReal∗ᵛ + g.asEReal∗

/-- Evaluating the dual objective gives the value `f^*(-u) + g^*(u)`. -/
@[simp] theorem fenchelDualObjective_apply (f g : H → Set.Ioi (⊥ : EReal)) (u : H) :
    fenchelDualObjective f g u = f.asEReal∗ (-u) + g.asEReal∗ u :=
  rfl

/-- The canonical dual objective is the raw pointwise sum of the reflected conjugate of `f` and
the conjugate of `g`. -/
@[simp] theorem fenchelDualObjective_eq_add_conjugates (f g : H → Set.Ioi (⊥ : EReal)) :
    fenchelDualObjective f g = f.asEReal∗ᵛ + g.asEReal∗ :=
  rfl

/-- The dual optimal value `μ*`, defined as the infimum of the range of the dual objective. -/
def dualOptimalValue (f g : H → Set.Ioi (⊥ : EReal)) : EReal :=
  sInf (Set.range (fenchelDualObjective f g))

/-- The dual optimal value is the infimum of the range of the canonical dual objective
`fenchelDualObjective f g`. -/
theorem dualOptimalValue_def (f g : H → Set.Ioi (⊥ : EReal)) :
    dualOptimalValue f g = sInf (Set.range (fenchelDualObjective f g)) :=
  rfl

/-- The dual optimal value is the indexed infimum of the canonical dual objective. -/
theorem dualOptimalValue_eq_iInf_fenchelDualObjective (f g : H → Set.Ioi (⊥ : EReal)) :
    dualOptimalValue f g = ⨅ u : H, fenchelDualObjective f g u :=
  rfl

open Classical in
/-- The duality gap attached to the primal objective `x ↦ f(x) + g(x)` and the
dual objective `u ↦ f^*(-u) + g^*(u)` is `0` in the exceptional case `μ = -μ* ∈ {±∞}`, and
otherwise it is the sum `μ + μ*` of the primal and dual optimal values. -/
def dualityGap (f g : H → Set.Ioi (⊥ : EReal)) : EReal :=
  if primalOptimalValue f g = -dualOptimalValue f g ∧
      (primalOptimalValue f g = (⊥ : EReal) ∨ primalOptimalValue f g = ⊤) then
    0
  else
    primalOptimalValue f g + dualOptimalValue f g

open Classical in
/-- The gap is zero when the two optimal values are opposite infinities, and is their sum
otherwise. -/
theorem dualityGap_def (f g : H → Set.Ioi (⊥ : EReal)) :
    dualityGap f g =
      if primalOptimalValue f g = -dualOptimalValue f g ∧
          (primalOptimalValue f g = (⊥ : EReal) ∨ primalOptimalValue f g = ⊤) then
        0
      else primalOptimalValue f g + dualOptimalValue f g :=
  rfl

end FenchelDuality

universe v

section CompositePrimal

variable {H : Type u} {K : Type v}
variable [SeminormedAddCommGroup H] [NormedSpace ℝ H]
variable [SeminormedAddCommGroup K] [NormedSpace ℝ K]

/-- The objective function of the primal composite problem associated with `f`, `g`, and `L`.
It is the canonical pointwise sum of `f.asEReal` and the pulled-back penalty `(g ∘ L).asEReal`. -/
def compositePrimalObjective
    (f : H → Set.Ioi (⊥ : EReal)) (g : K → Set.Ioi (⊥ : EReal)) (L : H →L[ℝ] K) :
    H → EReal :=
  primalObjective f (g ∘ L)

/-- Evaluating the composite primal objective gives the value `f(x) + g(Lx)`. -/
@[simp] theorem compositePrimalObjective_apply
    (f : H → Set.Ioi (⊥ : EReal)) (g : K → Set.Ioi (⊥ : EReal)) (L : H →L[ℝ] K) (x : H) :
    compositePrimalObjective f g L x = (f x : EReal) + (g (L x) : EReal) := by
  simp [compositePrimalObjective]

/-- The primal optimal value of the composite problem, defined as the infimum of the primal
objective range. -/
def compositePrimalOptimalValue
    (f : H → Set.Ioi (⊥ : EReal)) (g : K → Set.Ioi (⊥ : EReal)) (L : H →L[ℝ] K) :
    EReal :=
  primalOptimalValue f (g ∘ L)

/-- The composite primal optimal value is the infimum of the range of the composite primal
objective. -/
theorem compositePrimalOptimalValue_def
    (f : H → Set.Ioi (⊥ : EReal)) (g : K → Set.Ioi (⊥ : EReal)) (L : H →L[ℝ] K) :
    compositePrimalOptimalValue f g L = sInf (Set.range (compositePrimalObjective f g L)) := by
  rw [compositePrimalOptimalValue, primalOptimalValue_def, compositePrimalObjective]

end CompositePrimal

section FenchelRockafellarDuality

variable {H : Type u} {K : Type v}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup K] [InnerProductSpace ℝ K]

variable [CompleteSpace H] [CompleteSpace K]

/-- The minimizing dual objective of a continuous linear composite sends `v` to
`f^*(-L^*v) + g^*(v)`, where `L^*` is the Hilbert space adjoint of `L`. -/
def compositeDualObjective
    (f : H → Set.Ioi (⊥ : EReal)) (g : K → Set.Ioi (⊥ : EReal)) (L : H →L[ℝ] K) :
    K → EReal :=
  f.asEReal∗ᵛ ∘ L.adjoint + g.asEReal∗

/-- The composite dual objective is the sum of the reflected conjugate of `f`, pulled back along
`L.adjoint`, and the conjugate of `g`. -/
@[simp] theorem compositeDualObjective_eq_add_reflectedConjugates
    (f : H → Set.Ioi (⊥ : EReal)) (g : K → Set.Ioi (⊥ : EReal)) (L : H →L[ℝ] K) :
    compositeDualObjective f g L = f.asEReal∗ᵛ ∘ L.adjoint + g.asEReal∗ := rfl

/-- Evaluating the composite dual objective gives the value `f^*(-L^*v) + g^*(v)`. -/
@[simp] theorem compositeDualObjective_apply
    (f : H → Set.Ioi (⊥ : EReal)) (g : K → Set.Ioi (⊥ : EReal)) (L : H →L[ℝ] K) (v : K) :
    compositeDualObjective f g L v =
      f.asEReal∗ (-(L.adjoint v)) + g.asEReal∗ v := rfl

/-- The dual optimal value of the composite problem, defined as the infimum of the dual objective
range. -/
def compositeDualOptimalValue
    (f : H → Set.Ioi (⊥ : EReal)) (g : K → Set.Ioi (⊥ : EReal)) (L : H →L[ℝ] K) :
    EReal :=
  sInf (Set.range (compositeDualObjective f g L))

/-- The composite dual optimal value is the infimum of the range of the composite dual
objective. -/
theorem compositeDualOptimalValue_def
    (f : H → Set.Ioi (⊥ : EReal)) (g : K → Set.Ioi (⊥ : EReal)) (L : H →L[ℝ] K) :
    compositeDualOptimalValue f g L = sInf (Set.range (compositeDualObjective f g L)) := rfl

open Classical in
/-- For the primal problem `min_x f(x) + g(Lx)` and the dual problem
`min_v f^*(-L^*v) + g^*(v)`, the duality gap is `0` in the exceptional case
`μ = -μ* ∈ {±∞}` and otherwise equals `μ + μ*`. -/
def compositeDualityGap
    (f : H → Set.Ioi (⊥ : EReal)) (g : K → Set.Ioi (⊥ : EReal)) (L : H →L[ℝ] K) :
    EReal :=
  if compositePrimalOptimalValue f g L = -compositeDualOptimalValue f g L ∧
      (compositePrimalOptimalValue f g L = (⊥ : EReal) ∨
        compositePrimalOptimalValue f g L = ⊤) then
    0
  else
    compositePrimalOptimalValue f g L + compositeDualOptimalValue f g L

open Classical in
/-- The composite duality gap is zero when the primal and dual infima are opposite infinities,
and is their sum otherwise. -/
theorem compositeDualityGap_def
    (f : H → Set.Ioi (⊥ : EReal)) (g : K → Set.Ioi (⊥ : EReal)) (L : H →L[ℝ] K) :
    compositeDualityGap f g L =
      if compositePrimalOptimalValue f g L = -compositeDualOptimalValue f g L ∧
          (compositePrimalOptimalValue f g L = (⊥ : EReal) ∨
            compositePrimalOptimalValue f g L = ⊤) then
        0
      else
        compositePrimalOptimalValue f g L + compositeDualOptimalValue f g L := rfl

end FenchelRockafellarDuality

end ERealFunction

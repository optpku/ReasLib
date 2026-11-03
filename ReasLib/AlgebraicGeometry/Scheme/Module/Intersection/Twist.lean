/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.EulerCharacteristic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.TensorPower
public import ReasLib.AlgebraicGeometry.Scheme.Module.TensorPower.Multi

/-!
# Twists on closed subschemes

This leaf owns the tensor twists of a family of invertible modules after
pullback to a closed subscheme, together with their Euler characteristic over
a proper field base.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.Intersection

/-- The exponent of the multilinear monomial `∏ j : Fin d, X_j`. -/
def multilinearExponent (d : ℕ) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)

/-- The `{0, 1}`-valued exponent vector associated to a subset of the factors. -/
def subsetExponent {d : ℕ} (s : Finset (Fin d)) : Fin d → ℤ :=
  fun j ↦ if j ∈ s then 1 else 0

/-- The family obtained by pulling back all but the first factor of a nonempty finite family to a
closed subscheme. -/
noncomputable abbrev tailPullback
    {X : Scheme.{u}} {d : ℕ} (hd : 0 < d) (Z : X.IdealSheafData)
    (L : Fin d → X.Modules) : Fin (d - 1) → Z.subscheme.Modules :=
  fun i ↦
    (Scheme.Modules.pullback Z.subschemeι).obj
      (L (Fin.cast (Nat.succ_pred_eq_of_pos hd) i.succ))

end AlgebraicGeometry.Scheme.Modules.Intersection

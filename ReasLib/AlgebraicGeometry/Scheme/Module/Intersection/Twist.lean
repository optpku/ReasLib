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
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.InvertiblePower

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

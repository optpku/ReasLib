/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Fiber
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Restrict
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable.Coproduct
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import ReasLib.CategoryTheory.Sites.LocallyConstant.Finite
@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
noncomputable section
universe u
namespace AlgebraicGeometry.Scheme.FiniteEtale.GeometricFrames
variable {X : Scheme.{u}} (Y : FiniteEtale X)
/-- Degree uses the geometric fiber over the actual algebraic closure of the residue field. -/
def degree (x : X) : ℕ := by
  let Ω := AlgebraicClosure (X.residueField x)
  let point : Spec (.of Ω) ⟶ X :=
    Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x) Ω)) ≫ X.fromSpecResidueField x
  exact Nat.card (Scheme.FiniteEtale.fiber point |>.obj Y)
/-- The actual finite product parametrizes tuples of sections over the base. -/
abbrev tuples (n : ℕ) : FiniteEtale X := ∏ᶜ fun _ : Fin n ↦ Y
/-- Each coordinate is the native product projection. -/
abbrev coordinate (n : ℕ) (i : Fin n) : tuples Y n ⟶ Y := Pi.π _ i

end AlgebraicGeometry.Scheme.FiniteEtale.GeometricFrames

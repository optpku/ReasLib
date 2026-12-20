/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.CategoryTheory.Endomorphism
public import ReasLib.AlgebraicGeometry.FormalDeformation.ContinuousRepresentation
public import ReasLib.AlgebraicGeometry.FormalDeformation.DualNumber.Section
public import ReasLib.CategoryTheory.Fibered.InfinitesimalAutomorphisms
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Fiber

/-!
# Trivial dual-number lift of a continuous representation

Residue slices and scalar extension to the dual numbers for finite-dimensional
discrete-continuous representations.
-/

@[expose] public section

open CategoryTheory Functor
open scoped ChangeOfRings

noncomputable section

universe u

namespace ContinuousRep

section ToRepresentation

variable {Γ Λ k : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k] [Module.Finite Λ k]

/-- The `End`-valued representation associated with the stored `GL`-action. -/
def toRepresentation (X : ContinuousRep Γ Λ k) :
    Representation X.base.carrier Γ X.module :=
  (Units.coeHom _).comp X.ρ

/-- Reconstructing the `GL`-valued action from `toRepresentation` recovers `ρ`. -/
theorem toRepresentation_asGroupHom (X : ContinuousRep Γ Λ k) :
    (toRepresentation X).asGroupHom = X.ρ := by
  apply MonoidHom.ext
  intro γ
  apply Units.ext
  rfl

end ToRepresentation

variable (Γ Λ k : Type u) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k] [Module.Finite Λ k]
variable {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

end ContinuousRep

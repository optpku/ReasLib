/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommCompactModule
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactCharacters
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import ReasLib.Algebra.Homology.DerivedCategory.Ext.Adjunction
public import ReasLib.Algebra.Category.ModuleCat.Injective.Baer.Transfinite
public import ReasLib.CategoryTheory.Abelian.FunctorialInjectives.Adjunction
public import ReasLib.CategoryTheory.Action.ModuleCat.Cofree.Adjunction
public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.ChangeOfScalars
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# Fixed vectors over a noncommutative ring

For a discrete representation on a left `R`-module, `NoncommInvariants.submodule`
is the submodule of vectors fixed by every group element. Each action map is
`R`-linear, so the fixed vectors are closed under addition and left scalar
multiplication over any ring `R`.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Action.ModuleCat
noncomputable section
universe u v

namespace NoncommInvariants
variable (R : Type u) [Ring R]
variable (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Fixed vectors form a LEFT R-submodule even for noncommutative R. -/
def submodule (M : DiscreteModuleCat R G) : Submodule R M.obj.V where
  carrier := {m | ∀ g : G, (M.obj.ρ g).asHom.hom m = m}
  zero_mem' := by
    intro g
    exact (M.obj.ρ g).asHom.hom.map_zero
  add_mem' := by
    intro x y hx hy g
    rw [(M.obj.ρ g).asHom.hom.map_add, hx g, hy g]
  smul_mem' := by
    intro r x hx g
    rw [(M.obj.ρ g).asHom.hom.map_smul, hx g]

end NoncommInvariants

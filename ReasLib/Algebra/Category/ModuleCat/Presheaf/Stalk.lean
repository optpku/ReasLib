/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Topology.Sheaves.Presheaf
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Notation
public import ReasLib.Algebra.Category.Ring.Sheaf
public import ReasLib.Topology.Sheaves.Ring.Definition

/-!
# Stalks of presheaves of modules

This file provides the module-valued stalk functors and their germ-level API for a ring presheaf
on a topological space.  The commutative-ring specializations reuse the same underlying map and
only supply the changed scalar ring.
-/

@[expose] public section

open CategoryTheory

universe w u

noncomputable section

variable {X Y : TopCat.{w}}

namespace PresheafOfModules

/-- The morphism of stalk rings induced by a morphism of commutative-ring presheaves. -/
abbrev stalkRingMap {Z : TopCat.{u}} {R S : Z.Presheaf CommRingCat.{u}}
    (f : R ⟶ S) (x : Z) : R.stalk x ⟶ S.stalk x :=
  (TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map f


variable {Z : TopCat.{u}} {𝒪 : Z.Presheaf RingCat.{u}}

/-- The stalk of a presheaf of `𝒪`-modules, retaining its canonical module structure over the
stalk ring `𝒪ₓ`. -/
noncomputable abbrev stalkModuleCat
    (ℱ : PresheafOfModules 𝒪) (x : Z) : ModuleCat (𝒪.stalk x) :=
  ModuleCat.of (𝒪.stalk x)
    (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) ℱ.presheaf x)

/-- The underlying additive map on stalks induced by a morphism of presheaves of modules over a
fixed ring presheaf. -/
noncomputable abbrev stalkMapUnderlying
    {ℱ 𝒢 : PresheafOfModules 𝒪} (f : ℱ ⟶ 𝒢) (x : Z) :
    TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) ℱ.presheaf x →
      TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) 𝒢.presheaf x :=
  ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
    ((PresheafOfModules.toPresheaf 𝒪).map f)).hom

section CommRing

variable {𝒪c : Z.Presheaf CommRingCat.{u}}

/-- The stalk of a module presheaf over the underlying ring presheaf of `𝒪c`, retaining its
canonical module structure over the commutative-ring stalk `𝒪cₓ`. -/
noncomputable abbrev stalkModuleCatOfCommRing
    (ℱ : PresheafOfModules (CategoryTheory.Presheaf.ringPresheafOfComm 𝒪c))
    (x : Z) : ModuleCat (𝒪c.stalk x) :=
  ModuleCat.of (𝒪c.stalk x)
    (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) ℱ.presheaf x)

/-- The germ map from a module of sections to the stalk module, bundled as a morphism into
restriction of scalars along the germ map of rings. -/
@[stacks 007K "module-presheaf germ map"]
noncomputable def germToStalk
    (ℱ : PresheafOfModules (CategoryTheory.Presheaf.ringPresheafOfComm 𝒪c))
    (x : Z) (U : TopologicalSpace.Opens Z) (hx : x ∈ U) :
    ℱ.obj (Opposite.op U) ⟶
      (ModuleCat.restrictScalars (𝒪c.germ U x hx).hom).obj
        (stalkModuleCatOfCommRing ℱ x) :=
  ModuleCat.semilinearMapAddEquiv (𝒪c.germ U x hx).hom _ _
    { toFun := TopCat.Presheaf.germ ℱ.presheaf U x hx
      map_add' := (TopCat.Presheaf.germ ℱ.presheaf U x hx).hom.map_add
      map_smul' := PresheafOfModules.germ_smul ℱ x U hx }

end CommRing

end PresheafOfModules


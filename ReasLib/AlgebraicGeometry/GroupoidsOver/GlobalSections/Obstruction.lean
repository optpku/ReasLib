/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatOver
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.ChangeOfRings.Pullback
public import ReasLib.AlgebraicGeometry.GroupoidsOver.ObstructionTheory
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import ReasLib.CategoryTheory.Sites.Cohomology.Map
public import ReasLib.CategoryTheory.Functor.Exactness.Additive
public import ReasLib.Topology.Sheaves.Abelian
public import ReasLib.Topology.Sheaves.Pullback.FreeAbelianYoneda
public import ReasLib.RingTheory.RingHom.SquareZero
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.OfPresheaf
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Equivalence
public import ReasLib.AlgebraicGeometry.GroupoidsOver.GlobalSections.BaseChange

/-!
# Obstructions to lifting global sections

The obstruction module is the first cohomology of the pulled-back module tensored with
an associated module sheaf. Square-zero extensions give connecting classes through the
pulled base-kernel tensor sequence.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open TopologicalSpace TopCat
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

-- The module interface exposes canonical constructions while keeping their one-use maps private.
-- These compatibility settings affect visibility only, without adding mathematical instances.
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

universe u

namespace AlgebraicGeometry.GroupoidsOver.GlobalSections

variable {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ]
variable {W : Scheme.{u}} (w : W ⟶ Spec (CommRingCat.of Λ))
variable (F : W.Modules)

section Extension

variable {A A' : Type u} [CommRing A] [CommRing A']
variable (a : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of Λ))
variable (a' : Spec (CommRingCat.of A') ⟶ Spec (CommRingCat.of Λ))
variable (π : A' →+* A) [π.IsSquareZeroExtension]
variable (hπ : Spec.map (CommRingCat.ofHom π) ≫ a' = a)

/-- The map of affine test schemes associated to a compatible extension of rings. -/
def extensionOverMap : Over.mk a ⟶ Over.mk a' :=
  Over.homMk (Spec.map (CommRingCat.ofHom π)) hπ

/-- The map of base changes induced by an extension of affine test rings. -/
def extensionHom : baseChange w (Over.mk a) ⟶ baseChange w (Over.mk a') :=
  baseChangeMap w (extensionOverMap a a' π hπ)

/-- The restriction map to the pushforward of pullback along the extension morphism. -/
def extensionRestrictionMap : modulePullback w F (Over.mk a') ⟶
    (Scheme.Modules.pushforward (extensionHom w a a' π hπ)).obj
      ((Scheme.Modules.pullback (extensionHom w a a' π hπ)).obj
        (modulePullback w F (Over.mk a'))) :=
  (Scheme.Modules.pullbackPushforwardAdjunction (extensionHom w a a' π hπ)).unit.app _

-- Definitional comparison of the natural pullback isomorphisms requires a larger kernel budget.

end Extension

section Extension

variable {A A' : Type u} [CommRing A] [CommRing A']
variable (a : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of Λ))
variable (a' : Spec (CommRingCat.of A') ⟶ Spec (CommRingCat.of Λ))
variable (π : A' →+* A) [π.IsSquareZeroExtension]
variable (hπ : Spec.map (CommRingCat.ofHom π) ≫ a' = a)

end Extension

end AlgebraicGeometry.GroupoidsOver.GlobalSections

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocalizedChern.DerivedEnvelopeCaps
public import ReasLib.AlgebraicGeometry.LocalizedChern.BaseChange
public import ReasLib.AlgebraicGeometry.LocalizedChern.Mixed
public import ReasLib.AlgebraicGeometry.BivariantClass.Cutoff.Completion
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Pullback

/-!
# Localized Chern classes by envelope descent

The cap operation is descended from the ordinary localized classes of all actual
finite locally free envelope models, with values on the inverse-image center.
The mixed series extends the graph-defined series to every perfect object with
an envelope representative. The construction uses schemes and the existing Chow
theory; extension to ringed topoi requires an analogous intersection theory.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern.EnvelopeClasses

variable {S : Scheme.{u}} [UniversallyCatenary S]
variable {δ : S → ℤ} [IsDimensionFunction δ]
variable {X : Over S} [LocallyOfFiniteType X.hom] {Z : Scheme.{u}}
variable (i : Z ⟶ X.left) [IsClosedImmersion i]

variable (E : RingedSpace.ModuleDerived X.left.toRingedSpace)

variable (p : ℕ)

section Models

variable {V W : Over S} [LocallyOfFiniteType V.hom] [LocallyOfFiniteType W.hom]
variable (g : V ⟶ X) (j : W ⟶ V) [IsClosedImmersion j.left]
variable (a : W ⟶ Over.mk (i ≫ X.hom))
variable (square : IsPullback a.left j.left i g.left)

end Models

end AlgebraicGeometry.LocalizedChern.EnvelopeClasses

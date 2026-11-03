/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.DerivedInvariants
public import ReasLib.AlgebraicGeometry.Scheme.FundamentalGroup.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LocallyConstantPullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteLocallyConstant.Forward

/-!
# Ambient geometric invariants and cohomology

Restrict arithmetic representations to the geometric fundamental group and derive
invariants on all discrete continuous modules. Finite-type inputs are included
after taking the right derived functor.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Action.ModuleCat
open CategoryTheory.Functor
open AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField.Ambient

variable {k : Type u} [Field k]
variable (Λ : Type (u + 1)) [CommRing Λ]
variable (X : SchemeOverField k)
variable [ConnectedSpace X.left] [ConnectedSpace (geometricBaseChange X)]
variable [ConnectedSpace (Spec (CommRingCat.of k))]
variable [CompactSpace X.left] [QuasiSeparatedSpace X.left]
variable (ηbar : GeometricPoint (geometricBaseChange X))

end AlgebraicGeometry.SchemeOverField.Ambient

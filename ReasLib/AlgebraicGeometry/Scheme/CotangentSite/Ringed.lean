/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CotangentSite.Sheafification
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.UniverseLift
public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.HomOfCocontinuous
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.HomOfSite

/-!
# Ringed topoi of polynomial affine diagrams

Pulling global functions back along a diagram induces a map between associated
sheaves. These sheaves are sheafifications of the displayed presheaves of
functions, including at the empty open; their comparison formulas use units.
The projection to the small Zariski site uses its existing lifted coefficient
sheaf. Unifying this construction with the algebraic-space version over an
arbitrary base site is a natural further generalization.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CotangentSite

variable (Λ : CommRingCat.{u}) (X : Scheme.{u}) [X.Over (Spec Λ)]

end AlgebraicGeometry.Scheme.CotangentSite

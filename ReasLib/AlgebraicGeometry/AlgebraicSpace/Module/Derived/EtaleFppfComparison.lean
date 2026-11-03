/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Pullback.Universe
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Comparison
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback.Composition
public import ReasLib.AlgebraicGeometry.RingedSite.Module.UniverseLift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Fppf.Ringed

/-!
# Derived étale–fppf comparison for modules on algebraic spaces

The canonical comparison maps are the degree-zero adjunction units followed by the
comparison from ordinary direct image to total right-derived direct image.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Etale
open AlgebraicGeometry.AlgebraicSpace.Fppf
open RingedSite RingedSite.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.AssociatedModule

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.AssociatedModule

end

end

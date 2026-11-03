/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.LiftedStructureSheaf
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Derived.AffineFppf
public import ReasLib.AlgebraicGeometry.GroupoidsOver.StructureSheaf

/-!
# Actual coefficient sheaves for the same-universe forward comparison

The affine coefficient sheaf is the restriction of the lifted global-functions
sheaf. Its underlying presheaf agrees with the chaotic affine coefficients by
the identity ring maps. No commutative-ring sheafification or identity Kan
extension is selected here.
-/

@[expose] public section
open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
open RingedSite RingedSite.Hom
noncomputable section
universe u

namespace AlgebraicGeometry.GroupoidsOver
variable {S : Scheme.{u}} (X : GroupoidsOver S)

end AlgebraicGeometry.GroupoidsOver

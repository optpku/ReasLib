/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.RationalBridge
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Semistable

/-!
# Stable morphisms of schemes

A morphism of schemes is a stable family of curves when it is at-worst-nodal
of relative dimension one, the unit `𝒪_S ⟶ f_* 𝒪_X` remains an isomorphism
after every base change, and every residue-field fibre has genus at least two
and has neither a rational tail nor a rational bridge. Properness is a separate
condition on this generalized scheme predicate.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open AlgebraicGeometry.RingedSpace.Hom
open AlgebraicGeometry.Scheme.Hom
open SheafOfModules

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

namespace IsStableFibre

end IsStableFibre

end AlgebraicGeometry.SchemeOverField

namespace AlgebraicGeometry

open SchemeOverField

namespace IsStableFamily

end IsStableFamily

end AlgebraicGeometry

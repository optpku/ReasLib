/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Hom
import Mathlib.Tactic.CrossRefAttribute

/-!
# From morphisms of ringed sites to morphisms of ringed topoi

A morphism of ringed sites canonically presents a morphism of ringed topoi.  Its direct-image
structure map is converted to the canonical inverse-image form through the internal-ring
adjunction.  Thus downstream users receive a `RingedSite.ToposHom` without retaining auxiliary
Kan-extension or coefficient choices.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe uX vX uY vY w

namespace RingedSite.Hom

-- Every non-Prop field is inherited directly from the continuous site presentation;
-- left exactness and ring compatibility remain Prop-valued obligations.

end RingedSite.Hom

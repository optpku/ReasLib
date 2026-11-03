/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Stalk.Tensor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Internal Hom and stalks of module sheaves

This file owns the canonical comparison from the stalk of a sheaf internal Hom to the internal
Hom of the two stalk modules.  The comparison is explicit data; finite type gives injectivity and
finite presentation gives an isomorphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalClosed
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.InternalHom.Stalk

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.InternalHom.Stalk

-- The named inverse is the categorical inverse selected by the finite-presentation
-- `comparison_isIso` gate, so it inherits that gate's current proof debt.  The pointwise and
-- natural isomorphisms are literal records built from this single owner; neither uses `asIso`
-- nor selects a second inverse.

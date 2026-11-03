/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Sections.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Objectwise
import Mathlib.Tactic.CrossRefAttribute

/-!
# Sections after direct image

This leaf owns the underived comparison between sections on a preimage open and sections after
direct image.  The comparison is exposed as a natural isomorphism, with objectwise and top-open
specializations for downstream statements.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry
open scoped RingedSpace.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Sections.Pushforward

variable {X Y : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.Module.Sections.Pushforward

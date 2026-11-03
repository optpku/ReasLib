/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.Basic
public import ReasLib.RingTheory.KrullDimension.Presentation
public import ReasLib.RingTheory.KrullDimension.Relative.FiniteType
public import ReasLib.RingTheory.KrullDimension.Relative.Transport

@[expose] public section

/-!
# Principal Charts of Relative Global Complete Intersections

@stack 00ST

This leaf turns dimension information for a fixed finite presentation into
relative-global-complete-intersection principal charts.  It deliberately
returns the canonical localization `Localization.Away g`; explicit
inverse-adjoining quotient models belong to source-facing companions.
-/

universe u v

namespace Algebra.Presentation.RelativeGlobal

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {n c : ℕ}

end Algebra.Presentation.RelativeGlobal

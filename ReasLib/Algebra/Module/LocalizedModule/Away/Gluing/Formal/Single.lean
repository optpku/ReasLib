/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.RingHom.Flat
public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.BaseChange
public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.OfModule
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
import Mathlib.Tactic.CrossRefAttribute

/-!
# Single-principal-open formal gluing

This leaf is the reusable single-element specialization of formal gluing.  It
keeps the ring map explicit, and packages the overlap square and the induced
module pullback functor without importing any chapter file.

@stack 05ES
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open scoped CategoricalPullback

universe u

noncomputable section

namespace LocalizedModule.Away.FormalGluing

namespace Single

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The one-point principal-open family associated with `f : R`. -/
@[stacks 05ES "single principal-open family"]
abbrev family (f : R) : Fin 1 → R := fun _ ↦ f

/-- The canonical map between the two single principal-open overlap rings. -/
@[stacks 05ES "single principal-open overlap map"]
abbrev overlapMap (φ : R →+* S) (f : R) :
    Localization.Away f →+* Localization.Away (φ f) :=
  Localization.awayMap φ f

/-- The direct base-to-overlap ring map, kept explicit for ring-hom-parametric APIs. -/
@[stacks 05ES "single principal-open base-to-overlap map"]
abbrev baseToOverlap (φ : R →+* S) (f : R) :
    R →+* Localization.Away (φ f) :=
  (algebraMap S (Localization.Away (φ f))).comp φ

end Single

end LocalizedModule.Away.FormalGluing

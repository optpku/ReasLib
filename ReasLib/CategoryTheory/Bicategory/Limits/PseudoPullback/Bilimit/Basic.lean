/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Bilimit.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Hom.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.PseudoCone.Bilimit
import Mathlib.Tactic.CrossRefAttribute

/-!
# Basic bilimit API for pseudopullback squares

This file specializes the neutral conical-bilimit existence and bundle API to readable
pseudopullback squares. Universal lifts, their functoriality, and equivalences between chosen
apices live in downstream leaves.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory

open Bicategory

namespace Bicategory

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z : B}

/- Proof strategy: bundle `S.toPseudoCone` with `BilimitCone.ofIsBilimit`, then apply
`HasBilimit.mk`. -/

/- Proof strategy: normalize an arbitrary locally discrete walking-cospan pseudofunctor to the
canonical cospan on its two generating maps, use `h`, and transport the bilimit across the
resulting diagram equivalence. -/

namespace PseudoPullbackCone

variable {f : x ⟶ z} {g : y ⟶ z}

/- Proof strategy: use the supplied proof as the `BilimitCone` field without selecting any
additional cone data. -/

/- Proof strategy: unfold `toBilimitCone` and apply `BilimitCone.ofIsBilimit_cone`. -/

end PseudoPullbackCone

namespace BilimitCone

variable {f : x ⟶ z} {g : y ⟶ z}

/- Proof strategy: apply `PseudoPullbackCone.ofPseudoCone.pt`. -/

/- Proof strategy: apply `PseudoPullbackCone.ofPseudoCone.fst`. -/

/- Proof strategy: apply `PseudoPullbackCone.ofPseudoCone.snd`. -/

/- Proof strategy: apply `PseudoPullbackCone.ofPseudoCone.iso`. -/

end BilimitCone

namespace PseudoPullbackCone

variable {f : x ⟶ z} {g : y ⟶ z}

/- Proof strategy: unfold both bundle bridges and apply `ofPseudoCone.toPseudoCone`. -/

end PseudoPullbackCone

namespace BilimitCone

variable {f : x ⟶ z} {g : y ⟶ z}

end BilimitCone

/- Data audit (mathlib 4.32): both bundle bridges preserve the explicitly supplied cone data.
Any `sorryAx` dependency is confined to bilimit evidence and inherited pseudocone coherence;
neither direction chooses an apex, projection, comparison, or universal map. -/

end Bicategory

end CategoryTheory

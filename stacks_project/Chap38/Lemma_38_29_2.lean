/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.FormalCompletion.Boundedness
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open RingedSite.Hom.DerivedAdjunction
open RingedSpace.moduleDerivedPushforward.Composition

noncomputable section

universe u

/- Lemma 38.29.2: for a compatible pseudo-coherent formal-completion system on
infinitesimal thickenings, the quasi-coherent coreflection of an ambient
homotopy limit of the naturally identified pushed-forward stages is bounded above. -/


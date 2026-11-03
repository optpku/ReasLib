/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.CanonicalClass
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open DerivedCategory
open SheafOfModules.RingedSite
open RingedSite.Hom.ModuleDerived

noncomputable section

universe u v w

-- Local instance justification (defeq pin): RingedSiteDerived fixes the standard derived category, while Q, singleFunctor, and the derived-tensor interfaces have a free HasDerivedCategory parameter; this registration selects that same standard presentation.

/- Lemma 91.16.2: the canonical degree-two obstruction associated to a locally surjective
square-zero ring-sheaf morphism is natural in all morphisms of bounded-above derived modules. -/


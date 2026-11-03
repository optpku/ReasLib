/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.CoveringGluing
import StacksCheckRecall

/-!
# Lemma 85.24.5

Derived modules on a covering, with cocycle isomorphisms, vanishing negative
self-Ext sheaves, and a uniform lower cohomological bound, glue uniquely up to
a unique compatible isomorphism.
-/

open CategoryTheory CategoryTheory.Limits
open RingedSite.ModuleDerived

universe ι u v w

/- Lemma 85.24.5: existence of a global derived module with compatible local
identifications. -/


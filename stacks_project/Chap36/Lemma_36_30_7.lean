/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Pushforward.Perfect.InternalHom

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.RingedSpace.ModuleDerived
open AlgebraicGeometry.Scheme.DerivedQCoh
open CategoryTheory.DerivedCategory
open CategoryTheory.MonoidalClosed
open scoped CartesianClosed
open RingedSite.Hom
open RingedSite.Hom.DerivedAdjunction

noncomputable section

universe u

/- Lemma 36.30.7 (1): if `f : X ⟶ S` is of finite presentation, `E` is perfect, and
`G` is a bounded complex whose terms are finitely presented, flat over `S`, and have proper
support over `S`, then `Rf_* RHom(E, Q(G))` is perfect. -/

/- Lemma 36.30.7 (2): under the same hypotheses, formation of `Rf_* RHom(E, Q(G))`
commutes with every cartesian base change via the canonical comparison map. -/


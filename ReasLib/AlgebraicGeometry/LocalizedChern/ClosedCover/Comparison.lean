/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.LocalizedExtension
public import ReasLib.AlgebraicGeometry.LocalizedChern.CapPushforward
public import ReasLib.AlgebraicGeometry.LocalizedChern.DisjointSupport
public import ReasLib.AlgebraicGeometry.LocalizedChern.EnlargeCenter

/-!
# Comparing localized Chern classes on closed covers

This module re-exports the bivariant constructions used to compare localized Chern
classes on closed covers. Its imports gather localized extensions, intersection
and restriction of bivariant classes, the disjoint-support setting, and proper
pushforward along closed immersions for enlarging the support.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

open ChernClass.Derived

namespace Situation

end Situation

end AlgebraicGeometry.LocalizedChern

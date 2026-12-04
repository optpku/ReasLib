/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocalizedChern.Classes
public import ReasLib.AlgebraicGeometry.BivariantClass.ProperPushforward
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ClosedImmersion.Proper

/-!
# Enlarging the support of a localized Chern class

This module gathers the localized Chern class setting and bivariant proper
pushforward for comparing classes on nested closed supports. It re-exports
the properness interface for closed immersions and the cartesian square used
to evaluate a pushed-forward bivariant class.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

namespace Situation

end Situation

end AlgebraicGeometry.LocalizedChern

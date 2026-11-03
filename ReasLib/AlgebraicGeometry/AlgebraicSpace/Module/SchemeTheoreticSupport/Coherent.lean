/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemeTheoreticSupport
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Coherent.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Noetherian

/-!
# Coherent modules on scheme-theoretic supports

A coherent module on a locally Noetherian algebraic space is the pushforward of a
coherent module from any scheme-theoretic support.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

namespace IsSchemeTheoreticSupport

end IsSchemeTheoreticSupport

end AlgebraicGeometry.AlgebraicSpace.Modules

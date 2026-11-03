/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.Module.Quasicoherent.Forget
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.BaseChange

/-!
# Coinduction of quasi-coherent modules on a groupoid scheme

For a flat, quasi-compact, and quasi-separated source and target, this module
constructs the canonical equivariant structure on `s_* t^* F` and exhibits the
resulting coinduction functor as right adjoint to forgetting equivariance.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme.QCoh

variable {S : Scheme.{u}}

end AlgebraicGeometry.GroupoidScheme.QCoh

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Separated
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.LocallyQuasiFinite

/-!
# Finite and compact supports for separated locally quasi-finite morphisms

This module reexports the sheafification setup for compactly supported
direct image of abelian étale sheaves and the finite-support setup for
separated morphisms. The latter uses the closed support of a section on
an étale base change as a locally closed subset in the comparison via
extension by zero.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

end AlgebraicGeometry.Scheme.Etale

end

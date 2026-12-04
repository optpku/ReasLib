/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.Existence
public import ReasLib.AlgebraicGeometry.Scheme.FiniteTypeSeparatedOver
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.RightAdjoint
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.ToUnbounded

/-!
# Compactification and derived functors for upper shriek

This module gathers the compactification interface and the category of separated
finite-type schemes over a Noetherian base. It re-exports derived quasicoherent
pullback, the imports for the right adjoint to derived pushforward, and the
inclusions from boundedness subcategories into the unbounded derived category
with the same cohomology condition.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

namespace FiniteTypeSeparatedOver

end FiniteTypeSeparatedOver

namespace Compactification.Of

end Compactification.Of

end AlgebraicGeometry.Scheme

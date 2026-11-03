/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Flat
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pushforward
public import ReasLib.CategoryTheory.Monoidal.Closed.LaxMonoidal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback and internal Hom on ringed sites

This file owns the canonical comparison from the pullback of an internal Hom to the internal Hom
of the pullbacks.  The construction only needs the lax monoidal structure on module pullback; its
isomorphism criterion additionally uses monoidality, finite presentation, and exactness.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed
open Functor.LaxMonoidal

noncomputable section

universe uX vX uY vY w z

namespace RingedSite.Hom

section ComparisonAPI

section Comparison

namespace PullbackInternalHom

end PullbackInternalHom

namespace PullbackInternalHom

end PullbackInternalHom

end Comparison

end ComparisonAPI

section IsIso

namespace PullbackInternalHom

end PullbackInternalHom

end IsIso

end RingedSite.Hom

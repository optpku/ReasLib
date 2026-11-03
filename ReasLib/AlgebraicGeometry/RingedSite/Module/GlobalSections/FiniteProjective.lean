/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.FiniteProjective
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Retract
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite-projective module sheaves and global sections

Global sections identify retracts of finite free module sheaves with finite-projective modules
over the global-sections ring.  The restricted functor is concrete; its landing proof and
equivalence are kept as separate propositions.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace RingedSite.Hom

variable  [UnivLE.{u, w}]

end RingedSite.Hom

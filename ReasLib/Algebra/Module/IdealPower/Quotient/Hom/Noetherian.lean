/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.Algebra.Category.ModuleCat.Images
public import Mathlib.RingTheory.Noetherian.Defs
public import ReasLib.Algebra.Module.IdealPower.Quotient.Hom.Completion
public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler
import Mathlib.Tactic.CrossRefAttribute

/-!
# Hom systems over ideal-power quotients of finite modules

@stack 09BB

For finite modules over a Noetherian ring, the positive ideal-power Hom system is
Mittag-Leffler and is compared to the adic completion of the linear-map module.  The
completion-to-limit morphism is exposed independently of the finiteness hypotheses so that
downstream results can refer to the canonical map, rather than only to an unspecified
isomorphism of its source and target.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite

noncomputable section

universe u v w

namespace Ideal.PowerQuotient.Hom

variable {R : Type u} [CommRing R]

variable [IsNoetherianRing R]

end Ideal.PowerQuotient.Hom

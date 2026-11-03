/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Algebra.Category.ProfiniteGrp.AbstractTrace
public import ReasLib.NumberTheory.Padics.PrimeTo.SourceArithmetic
public import ReasLib.NumberTheory.Padics.PrimeTo.ArithmeticBoundary
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Prime-to procyclic consequences of the continuous trace formula

Trivial coefficients give congruences and exact weighted point-count identities.
The conjugation unit has an explicit integral multiple with bounds controlled by
its first two point counts.
-/

@[expose] public section
open CategoryTheory ProfiniteGrp
open CategoryTheory.Action.ModuleCat
open ProfiniteGrp.ContinuousTrace
noncomputable section
universe u

namespace PadicInt.PrimeTo

variable (extension : DegreeExtension.{u}) (q : ℕ) (hq : 1 ≤ q)
variable {ι : ℕ+ → Type u} [∀ d, Fintype (ι d)]
variable (F : ∀ d, ι d → ConjClasses extension.middle)

variable (kernelEquiv : extension.G ≃ₜ* Multiplicative (PrimeTo q))
variable (unit : (PrimeTo q)ˣ) (frobenius : extension.middle)
variable (degree_frobenius : extension.deg frobenius = hatZOne)

end PadicInt.PrimeTo

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.Torsion.Basic
public import ReasLib.Algebra.Module.IdealPower.Quotient
public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler
public import ReasLib.CategoryTheory.Pro.Sequential.Isomorphism
import Mathlib.Tactic.CrossRefAttribute

/-!
# Homology of short complexes modulo powers of an ideal

@stack 0EGU

This file owns the canonical comparison

`H(S) / I ^ (n + 1) H(S) ⟶ H(S / I ^ (n + 1) S)`

for a short complex `S` of modules.  The zero-based sequential systems use exponent `n + 1`.
The quotient functor, the stage complexes, both towers, and the comparison morphisms are explicit;
the Noetherian finite-term theorem is stated separately from this data.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite

noncomputable section

universe u v

namespace CategoryTheory.ShortComplex.IdealPower

variable {A : Type u} [CommRing A]

/-- Quotienting by `I ^ (n + 1)` as an endofunctor of `ModuleCat A`. -/
@[stacks 0EGU "positive ideal-power quotient endofunctor"]
noncomputable def quotientFunctor (I : Ideal A) (n : ℕ) :
    ModuleCat.{v} A ⥤ ModuleCat.{v} A where
  obj M := Ideal.PowerQuotient.positiveStage I M n
  map f := Ideal.PowerQuotient.positiveMapApp I f n
  map_id M := Ideal.PowerQuotient.positiveMapApp_id I M n
  map_comp f g := Ideal.PowerQuotient.positiveMapApp_comp I f g n

/-- The canonical projection of a module to its quotient by `I ^ (n + 1)`. -/
@[stacks 0EGU "projection to a positive ideal-power quotient"]
noncomputable def quotientProjection (I : Ideal A) (n : ℕ) (M : ModuleCat.{v} A) :
    M ⟶ Ideal.PowerQuotient.positiveStage I M n :=
  ModuleCat.ofHom (Submodule.mkQ (I ^ (n + 1) • (⊤ : Submodule A M)))

/-- The positive ideal-power quotient of the ambient homology `H(S)` at stage `n`. -/
@[stacks 0EGU "positive ideal-power quotient of ambient short-complex homology"]
noncomputable abbrev ambientStage
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ) :
    ModuleCat.{v} A :=
  Ideal.PowerQuotient.positiveStage I S.homology n

/-- The canonical positive ideal-power quotient tower of the ambient homology `H(S)`. -/
@[stacks 0EGU "positive ideal-power quotient tower of ambient homology"]
noncomputable abbrev ambientTower
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) :
    SequentialInverseSystem (ModuleCat.{v} A) :=
  Ideal.PowerQuotient.positiveSystem I S.homology

namespace Comparison

end Comparison

/-- Finiteness of precisely the three terms of a short complex. -/
@[stacks 0EGU "finite terms of a short complex"]
def FiniteTerms (S : ShortComplex (ModuleCat.{v} A)) : Prop :=
  Module.Finite A S.X₁ ∧ Module.Finite A S.X₂ ∧ Module.Finite A S.X₃

namespace FiniteTerms

end FiniteTerms

end CategoryTheory.ShortComplex.IdealPower

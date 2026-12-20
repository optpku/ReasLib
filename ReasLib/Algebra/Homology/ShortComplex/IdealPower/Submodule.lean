/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.Noetherian.Basic
public import ReasLib.Algebra.Module.IdealPower.Submodule
public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import ReasLib.CategoryTheory.Pro.Sequential.Isomorphism
import Mathlib.Tactic.CrossRefAttribute

/-!
# Homology of adic submodule stages

This file owns the filtered-homology systems attached to a short complex of modules.  The
quotient-stage systems from `...ShortComplex.IdealPower` are a different construction and are
kept separate.  In particular, the stage at `n` here is the short complex obtained by taking
`I ^ n • ⊤` in each term.

@stack 0G3K
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite

noncomputable section

universe u v

namespace CategoryTheory.ShortComplex.IdealPower.Submodule

variable {A : Type u} [CommRing A]

/-- The short complex obtained by taking the `n`th adic stage termwise. -/
@[stacks 0G3K "adic stage of a short complex"]
abbrev stage (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ) :
    ShortComplex (ModuleCat.{v} A) :=
  S.map (Ideal.PowerSubmodule.functor I n)

/-- The homology module of the `n`th adic stage complex. -/
@[stacks 0G3K "adic stage homology"]
abbrev homologyStage (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ) :
    ModuleCat.{v} A :=
  (stage S I n).moduleCatLeftHomologyData.H

/-- The `n`th stage in the adic filtration of the ambient homology. -/
@[stacks 0G3K "ambient adic homology stage"]
abbrev ambientStage (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ) :
    ModuleCat.{v} A :=
  Ideal.PowerSubmodule.stageObj I S.moduleCatLeftHomologyData.H n

/-- The transition map on the adic stages of ambient homology. -/
@[stacks 0G3K "ambient adic homology transition"]
abbrev ambientTransition (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A)
    {m n : ℕ} (h : m ≤ n) : ambientStage S I n ⟶ ambientStage S I m :=
  Ideal.PowerSubmodule.inclusion I S.moduleCatLeftHomologyData.H h

/-- The inverse system of adic stages of ambient homology. -/
@[stacks 0G3K "ambient adic homology tower"]
noncomputable def ambientTower (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) :
    SequentialInverseSystem (ModuleCat.{v} A) :=
  Functor.ofOpSequence (fun n ↦ ambientTransition S I (Nat.le_succ n))

/-- The `n`th adic stage of the ambient cycle module. -/
@[stacks 0G3K "adic stage of ambient cycles"]
abbrev cyclesStage (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ) :
    ModuleCat.{v} A :=
  Ideal.PowerSubmodule.stageObj I S.moduleCatLeftHomologyData.K n

/-- The adic stage of cycles maps onto the corresponding stage of ambient homology. -/
@[stacks 0G3K "adic cycles to ambient homology stage"]
noncomputable abbrev cyclesStageToAmbient
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ) :
    cyclesStage S I n ⟶ ambientStage S I n :=
  Ideal.PowerSubmodule.mapObj I S.moduleCatLeftHomologyData.π n

/-- An adic-stage ambient cycle viewed in the middle term of the original short complex. -/
@[stacks 0G3K "adic ambient cycle representative"]
abbrev cyclesStageToMiddle
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (n : ℕ) :
    cyclesStage S I n ⟶ S.X₂ :=
  ModuleCat.ofHom (Ideal.PowerSubmodule.subtype I S.moduleCatLeftHomologyData.K n) ≫
    S.moduleCatLeftHomologyData.i

/-- The canonical middle-term map from a deep ambient-cycle stage to a shallower complex stage. -/
@[stacks 0G3K "canonical adic cycle map to a shallower middle stage"]
noncomputable abbrev cyclesStageToStageMiddle
    (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) {m n : ℕ} (h : m ≤ n) :
    cyclesStage S I n ⟶ (stage S I m).X₂ :=
  Ideal.PowerSubmodule.mapObj I S.moduleCatLeftHomologyData.i n ≫
    Ideal.PowerSubmodule.inclusion I S.X₂ h

/-- The canonical map `I^n H → H_(n-c)` supplied by the comparison theorem. -/
@[stacks 0G3K "eventual reverse map for filtered homology"]
abbrev ReverseMap (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (c n : ℕ) :=
  ambientStage S I n ⟶ homologyStage S I (n - c)

/-- The factor of `H_n → H` through `I^(n-c) H` used in the source statement. -/
@[stacks 0G3K "eventual forward factor for filtered homology"]
abbrev ForwardMap (S : ShortComplex (ModuleCat.{v} A)) (I : Ideal A) (c n : ℕ) :=
  homologyStage S I n ⟶ ambientStage S I (n - c)

namespace Comparison

/-! The shifted formulation is the reusable public surface.  The indexed `Comparison` structure
above remains as a source-facing bridge for statements which spell out `n - c` explicitly. -/

end Comparison

end CategoryTheory.ShortComplex.IdealPower.Submodule

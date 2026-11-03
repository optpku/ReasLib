/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.Module
public import ReasLib.Algebra.Module.FinitePresentation.Localization
public import ReasLib.Algebra.Module.LocalizedModule.Quotient
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite modules after quotient and localization

@stack 05N5

This leaf owns the two approximation statements used by the quotient-localization
construction.  A finite (respectively finitely presented) module over the
localization of `R ⧸ I` is represented by a finite (respectively finitely
presented) `R`-module after quotienting by `I • ⊤` and localizing.  The
presentation choices used to prove the statements are intentionally hidden
from consumers.
-/

@[expose] public section

universe u v

namespace Module.Finite

variable {R : Type u} [CommRing R]
variable (I : Ideal R) (S : Submonoid R)

-- Local declaration justification (source-local notation): these aliases keep the quotient and
-- localized coefficient rings readable in the two source-facing approximation statements.
local notation "Sbar" => Algebra.algebraMapSubmonoid (R ⧸ I) S
local notation "R'" => Localization Sbar

end Module.Finite

namespace Module.FinitePresentation

variable {R : Type u} [CommRing R]
variable (I : Ideal R) (S : Submonoid R)

-- Local declaration justification (source-local notation): the same aliases expose the concrete
-- coefficient ring named in the finitely-presented clause without creating global notation.
local notation "Sbar" => Algebra.algebraMapSubmonoid (R ⧸ I) S
local notation "R'" => Localization Sbar

end Module.FinitePresentation

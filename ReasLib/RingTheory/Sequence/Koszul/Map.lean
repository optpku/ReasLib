/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.RingTheory.Sequence.Koszul.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Maps of Koszul complexes

@stack 0GZJ

A linear map intertwining two linear forms induces a map of their Koszul complexes. The
degreewise exterior-power map is the computational owner; compatibility with the differentials
is a proof field of the bundled chain map.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace KoszulComplex

variable {R : Type u} [CommRing R]
variable {E : Type v} [AddCommGroup E] [Module R E]
variable {E' : Type v} [AddCommGroup E'] [Module R E']
variable {E'' : Type v} [AddCommGroup E''] [Module R E'']
variable {φ : E →ₗ[R] R} {φ' : E' →ₗ[R] R} {φ'' : E'' →ₗ[R] R}

/-- The degree-`n` exterior-power map underlying a map of Koszul complexes. -/
@[stacks 0GZJ "degreewise map of Koszul complexes"]
noncomputable def mapComponent (ψ : E →ₗ[R] E') (n : ℕ) :
    (ModuleCat.of R E).exteriorPower n ⟶ (ModuleCat.of R E').exteriorPower n :=
  ModuleCat.exteriorPower.map (ModuleCat.ofHom ψ) n

end KoszulComplex

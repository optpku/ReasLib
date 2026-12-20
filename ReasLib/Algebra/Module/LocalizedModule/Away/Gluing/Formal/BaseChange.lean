/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.BaseChange
public import ReasLib.RingTheory.Localization.Away.Map
public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.OfModule
import Mathlib.Tactic.CrossRefAttribute

/-!
# Base change of formal principal-open gluing

A commutative square of ring maps sends formal gluing data over its upper
edge to formal gluing data over its lower edge.  The source-gluing comparison
uses the canonical composition and family-transport isomorphisms for
principal-open gluing.

@stack 05EQ
-/

@[expose] public section

open CategoryTheory

universe u v w

noncomputable section

namespace LocalizedModule.Away.FormalGluing

variable {R S Rp Sp : Type u}
variable [CommRing R] [CommRing S] [CommRing Rp] [CommRing Sp]
variable {ι : Type w} {f : ι → R}

/-- The global-module component of the comparison between base-changing a
canonical formal gluing object before or after applying `Can`. -/
@[stacks 05EQ "canonical formal gluing global base-change comparison"]
noncomputable def canBaseChangeGlobalIso
    (φ : R →+* S) (ψ : R →+* Rp) (θ : S →+* Sp) (φp : Rp →+* Sp)
    (hcomm : θ.comp φ = φp.comp ψ) (M : ModuleCat.{max u v} R) :
    (ModuleCat.extendScalars φp).obj
        ((ModuleCat.extendScalars ψ).obj M) ≅
      (ModuleCat.extendScalars θ).obj
        ((ModuleCat.extendScalars φ).obj M) :=
  ((ModuleCat.extendScalarsCommSq θ φp φ ψ hcomm).iso.symm).app M

end LocalizedModule.Away.FormalGluing

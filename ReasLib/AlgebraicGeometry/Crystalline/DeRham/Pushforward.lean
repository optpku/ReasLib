/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Embedding.Basic
public import ReasLib.AlgebraicGeometry.Crystalline.Pushforward.Abelian
public import ReasLib.AlgebraicGeometry.Crystalline.DeRham
public import ReasLib.AlgebraicGeometry.Crystalline.Base

/-!
# Base data for crystalline de Rham pushforward

This module sets up the crystalline de Rham and abelian pushforward context
over a prime-local base. The divided powers on the base ideal sheaf are
compatible with restriction to basic affine opens, and the prime is nilpotent
on each affine open of the scheme over the divided-power base.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CrystallineModuleSheaf

universe u

namespace AlgebraicGeometry.Scheme.Crystalline

section

variable {p : ℕ} [Fact (Nat.Prime p)]
variable {S : Scheme.{u}} {I : S.IdealSheafData}
variable {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
variable {h_compatible :
  ∀ (V : S.affineOpens) (f : Γ(S, V)),
    (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
      (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
variable (s : S ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
variable {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}
variable (h_p : ∀ U : X.affineOpens, IsNilpotent (p : Γ(X, U)))

end

variable {p : ℕ} [Fact (Nat.Prime p)]
variable (B : Base.{u} p)

end AlgebraicGeometry.Scheme.Crystalline

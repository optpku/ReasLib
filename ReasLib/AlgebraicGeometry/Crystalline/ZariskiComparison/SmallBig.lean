/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Zariski
public import ReasLib.AlgebraicGeometry.Crystalline.ZariskiComparison
public import ReasLib.AlgebraicGeometry.Crystalline.Inclusion
public import ReasLib.CategoryTheory.Sites.BeckChevalley
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Zariski.Small

/-!
# Setup for comparing small and big crystalline and Zariski sites

The base ideal sheaf is quasi-coherent and carries divided powers compatible
with restriction to basic opens. The source lies over the closed subscheme
cut out by that ideal and has `p` nilpotent on affine sections. This module
brings the crystalline inclusion and Zariski comparison interfaces together
with Beck–Chevalley base change for studying the small and big sites.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u w

namespace AlgebraicGeometry.Scheme.Crystalline

variable {p : ℕ} [Fact (Nat.Prime p)]
variable {S : Scheme.{u}} (I : S.IdealSheafData)
variable (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
variable (h_compatible :
  ∀ (V : S.affineOpens) (f : Γ(S, V)),
    (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
      (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom)
variable (s : S ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
variable {X : Scheme.{u}} (x₀ : X ⟶ I.subscheme)
variable (h_p : ∀ U : X.affineOpens, IsNilpotent (p : Γ(X, U)))

variable [h_quasiCoherent : I.toModule.IsQuasicoherent]

end AlgebraicGeometry.Scheme.Crystalline

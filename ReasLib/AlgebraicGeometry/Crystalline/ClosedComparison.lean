/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Base
public import ReasLib.AlgebraicGeometry.Crystalline.Object
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Covering
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Small
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.CategoryTheory.Sites.Topos.Continuous

/-!
# The closed subscheme as a crystalline base

Given a crystalline base, `Base.closedBase` uses the closed subscheme cut out by
its divided power ideal as the source, with the identity as the map to that closed
subscheme. The construction requires that `p` act nilpotently on the ring of
functions of each affine open of the closed subscheme.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Crystalline

variable (S : Scheme.{u}) (I : S.IdealSheafData)
variable (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
variable (h_compatible :
  ∀ (V : S.affineOpens) (f : Γ(S, V)),
    (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
      (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom)
variable (X : Scheme.{u}) (x₀ : X ⟶ I.subscheme)

variable (p : ℕ) [Fact p.Prime]
variable (s : S ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
variable (h_p : ∀ U : X.affineOpens, IsNilpotent (p : Γ(X, U)))

variable (h_p₀ : ∀ U : I.subscheme.affineOpens, IsNilpotent (p : Γ(I.subscheme, U)))

namespace Base

variable {p : ℕ} [Fact p.Prime] (B : Base.{u} p)

/-- Replacing the source by the canonical closed subscheme gives a crystalline
base when the prime is locally nilpotent there. -/
def closedBase
    (h_p₀ : ∀ U : B.ideal.subscheme.affineOpens, IsNilpotent (p : Γ(B.ideal.subscheme, U))) :
    Base p :=
  { B with source := B.ideal.subscheme
           sourceToClosed := 𝟙 B.ideal.subscheme
           prime_nilpotent := h_p₀ }

end Base

end AlgebraicGeometry.Scheme.Crystalline


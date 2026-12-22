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
public import ReasLib.AlgebraicGeometry.DividedPowers.Scheme.Morphism

/-!
# The divided-power scheme of a crystalline base

A prime-local crystalline base determines a divided-power scheme.
`Base.dividedPowerScheme` packages the underlying scheme with its
quasi-coherent ideal sheaf and the compatible divided powers on sections
over affine opens.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry

namespace CrystallineObject

variable {S : Scheme.{u}} {I : S.IdealSheafData}
  {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
  {hc : ∀ (V : S.affineOpens) (f : Γ(S, V)),
    (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
      (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
  {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}

end CrystallineObject

namespace Scheme.Crystalline

variable {p : ℕ} [Fact p.Prime]

/-- The divided-power scheme underlying a prime-local crystalline base. -/
def Base.dividedPowerScheme (B : Base.{u} p) : DividedPowerScheme.{u} :=
  DividedPowerScheme.of B.scheme B.ideal B.quasiCoherent B.dividedPowers B.compatible

end Scheme.Crystalline
end AlgebraicGeometry

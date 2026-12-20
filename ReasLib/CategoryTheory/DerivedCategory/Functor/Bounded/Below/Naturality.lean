/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Below.Basic
public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Map.Naturality.Plus

/-!
# Naturality of bounded-below induced functors

An additive natural transformation induces a natural transformation on bounded-below derived
categories. The construction is obtained by applying the bounded-below homotopy naturality API
and then localizing.
-/

@[expose] public section

open CategoryTheory
open scoped CategoryTheory

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.NatTrans

variable {𝒜 : Type u₁} {ℬ : Type u₂}
  [Category.{v₁} 𝒜] [Category.{v₂} ℬ]
  [Preadditive 𝒜]

variable [Abelian ℬ] [HasDerivedCategory.{w} ℬ]
variable {F G H : 𝒜 ⥤ ℬ} [F.Additive] [G.Additive] [H.Additive]

/-- An additive natural transformation induces a natural transformation between the associated
functors `K⁺(𝒜) ⟶ D⁺(ℬ)`. -/
@[stacks 05T4 "bounded-below derived natural transformation"]
noncomputable def toBoundedBelowDerived (f : F ⟶ G) :
    F.toBoundedBelowDerived ⟶ G.toBoundedBelowDerived :=
  Functor.whiskerRight (Functor.Homotopy.Plus.natTrans f)
    (DerivedCategory.Plus.Qh : HomotopyCategory.Plus ℬ ⥤ DerivedCategory.Plus ℬ)

namespace toBoundedBelowDerived

end toBoundedBelowDerived

end CategoryTheory.NatTrans

namespace CategoryTheory.NatIso

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Preadditive A] [Abelian B] [HasDerivedCategory.{w} B]
  {F G : A ⥤ B} [F.Additive] [G.Additive]

end CategoryTheory.NatIso

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.ZariskiComparison
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Crystalline

universe u

section

variable {p : ℕ} [Fact (Nat.Prime p)]
    (S : Scheme.{u}) (I : S.IdealSheafData)
    (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
    (h_compatible :
      ∀ (V : S.affineOpens) (f : Γ(S, V)),
        (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
          (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom)
    (s : S ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
    (X : Scheme.{u}) (x₀ : X ⟶ I.subscheme)
    (h_p : ∀ U : X.affineOpens, IsNilpotent (p : Γ(X, U)))

/- Remark 60.9.4 (Comparison with Zariski site) (1): the small crystalline
   forgetful functor is continuous. -/

/- Remark 60.9.4 (Comparison with Zariski site) (2): the small crystalline
   forgetful functor is cocontinuous. -/

/- Remark 60.9.4 (Comparison with Zariski site) (3): the forgetful functor
   preserves products and fibre products via finite nonempty limits. -/

/- Remark 60.9.4 (Comparison with Zariski site) (4): these properties induce
   the canonical morphism from the small crystalline topos to the small Zariski topos. -/

end

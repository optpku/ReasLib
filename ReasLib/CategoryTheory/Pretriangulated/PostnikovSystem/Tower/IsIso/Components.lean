/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Iso.Explicit
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Tower.IsIso.Basic

/-!
# Auxiliary Component Isomorphisms of Sequential Postnikov Towers

This leaf turns the explicitly supplied auxiliary part of a levelwise-invertibility
certificate into component isomorphisms. Consumers can therefore use these inverses
without installing proof-local `IsIso` instances.
-/

@[expose] public section

open CategoryTheory.Pretriangulated

noncomputable section

universe v u

namespace CategoryTheory.PostnikovSystem.Tower

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ k : ℤ, Functor.Additive (shiftFunctor D k)] [Pretriangulated D]
variable {T T' : Tower D}

namespace Hom.IsLevelwiseIso

/-- The auxiliary-object isomorphism determined by a levelwise-invertible tower morphism. -/
@[stacks 0D8Z "auxiliary-object isomorphism of a levelwise Postnikov-tower isomorphism"]
noncomputable def yIso {f : T ⟶ T'} (hf : f.IsLevelwiseIso) (n : ℕ) :
    T.Y n ≅ T'.Y n :=
  (hf n).toIso

end Hom.IsLevelwiseIso

end CategoryTheory.PostnikovSystem.Tower

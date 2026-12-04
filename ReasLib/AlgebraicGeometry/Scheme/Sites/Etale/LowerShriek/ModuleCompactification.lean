/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.FixedInterior
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.Compactification
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.LocallyQuasiFinite.Separated
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.Forget
public import ReasLib.CategoryTheory.Sites.Pullback.SheafCompose

/-!
# Compactification setup for étale sheaves of modules

For a separated quasi-finite morphism between quasi-compact,
quasi-separated schemes, this module sets up the comparison of direct
image with compact support with extension by zero into a chosen
compactification followed by proper direct image. The assumptions cover
sheafification and the left Kan extensions along the open immersion,
including their compatibility with forgetting the coefficient module
structure.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.Sheaf
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {Y : Scheme.{u}} (X : Over Y) (Λ : Type u) [Ring Λ]
variable [IsSeparated X.hom] [Scheme.Hom.QuasiFinite X.hom]
variable [CompactSpace Y] [QuasiSeparatedSpace Y]
variable [CompactSpace X.left] [QuasiSeparatedSpace X.left]
variable (P : Compactification.Of Y X)
variable [HasSheafify X.left.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ U : X.left.Etale,
  HasWeakSheafify (X.left.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [HasSheafify P.obj.right.left.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ U : P.obj.right.left.Etale,
  HasWeakSheafify (P.obj.right.left.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ U : Y.Etale,
  HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [∀ F : X.left.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (etaleRestriction (Compactification.Of.ι P)).op.HasLeftKanExtension F]
variable [X.left.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [P.obj.right.left.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [Y.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify P.obj.right.left.smallEtaleTopology AddCommGrpCat.{u}]
variable [Y.smallEtaleTopology.PreservesSheafification
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [P.obj.right.left.smallEtaleTopology.PreservesSheafification
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [∀ F : X.left.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
  (etaleRestriction (Compactification.Of.ι P)).op.HasLeftKanExtension F]
variable [(forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).PreservesLeftKanExtensions
  (etaleRestriction (Compactification.Of.ι P)).op]
-- Local declaration justification (metaprogramming implementation): Lean's module elaborator
-- must retain these private comparison maps and laws in the public isomorphism implementation.

-- Local declaration justification (metaprogramming implementation): Lean's module elaborator
-- must retain these private comparison maps and laws in the public isomorphism implementation.

-- Local declaration justification (metaprogramming implementation): Lean's module elaborator
-- must retain these private comparison maps and laws in the public isomorphism implementation.

-- Local declaration justification (metaprogramming implementation): Lean's module elaborator
-- must retain these private comparison maps and laws in the public isomorphism implementation.

-- Local declaration justification (metaprogramming implementation): Lean's module elaborator
-- must retain these private comparison maps and laws in the public isomorphism implementation.

-- Local declaration justification (metaprogramming implementation): Lean's module elaborator
-- must retain these private comparison maps and laws in the public isomorphism implementation.

-- Local declaration justification (metaprogramming implementation): Lean's module elaborator
-- must retain these private comparison maps and laws in the public isomorphism implementation.

-- Local declaration justification (metaprogramming implementation): Lean's module elaborator
-- must retain these private comparison maps and laws in the public isomorphism implementation.

-- Local declaration justification (metaprogramming implementation): Lean's module elaborator
-- must retain these private comparison maps and laws in the public isomorphism implementation.

-- Local declaration justification (metaprogramming implementation): Lean's module elaborator
-- must retain these private comparison maps and laws in the public isomorphism implementation.

-- Local declaration justification (metaprogramming implementation): Lean's module elaborator
-- must retain these private comparison maps and laws in the public isomorphism implementation.

-- Local declaration justification (metaprogramming implementation): Lean's module elaborator
-- must retain these private comparison maps and laws in the public isomorphism implementation.

-- Local declaration justification (metaprogramming implementation): Lean's module elaborator
-- must retain these private comparison maps and laws in the public isomorphism implementation.

-- Local declaration justification (metaprogramming implementation): Lean's module elaborator
-- must retain these private comparison maps and laws in the public isomorphism implementation.

end AlgebraicGeometry.Scheme.Etale

end

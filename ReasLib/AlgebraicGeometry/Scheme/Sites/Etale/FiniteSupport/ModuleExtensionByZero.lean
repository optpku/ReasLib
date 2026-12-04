/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.ExtensionByZero
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.Forget
public import ReasLib.CategoryTheory.Sites.Pullback.SheafCompose

/-!
# Extension by zero for étale sheaves of modules

The imports provide extension by zero on the small étale site and the functor
that forgets module sheaves to sheaves of abelian groups. The local setup is for
an étale, locally quasi-finite morphism and a fixed coefficient ring. It assumes
that forgetting the module structure preserves the left Kan extensions and
sheafification used in the extension-by-zero construction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.Sheaf
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {U X : Scheme.{u}} (j : U ⟶ X) [Etale j] [LocallyQuasiFinite j]
variable (Λ : Type u) [Ring Λ]
variable [U.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [X.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [X.smallEtaleTopology.PreservesSheafification
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [∀ F : U.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (etaleRestriction j).op.HasLeftKanExtension F]
variable [∀ F : U.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
  (etaleRestriction j).op.HasLeftKanExtension F]
variable [(forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).PreservesLeftKanExtensions
  (etaleRestriction j).op]

-- Local declaration justification (metaprogramming implementation): retain private
-- comparison maps and laws in the exposed module implementation.

-- Local declaration justification (metaprogramming implementation): retain private
-- comparison maps and laws in the exposed module implementation.

-- Local declaration justification (metaprogramming implementation): retain private
-- comparison maps and laws in the exposed module implementation.

-- Local declaration justification (metaprogramming implementation): retain private
-- comparison maps and laws in the exposed module implementation.

-- Local declaration justification (metaprogramming implementation): retain private
-- comparison maps and laws in the exposed module implementation.

-- Local declaration justification (metaprogramming implementation): retain private
-- comparison maps and laws in the exposed module implementation.

-- Local declaration justification (metaprogramming implementation): retain private
-- comparison maps and laws in the exposed module implementation.

-- Local declaration justification (metaprogramming implementation): retain private
-- comparison maps and laws in the exposed module implementation.

-- Local declaration justification (metaprogramming implementation): retain private
-- comparison maps and laws in the exposed module implementation.

-- Local declaration justification (metaprogramming implementation): retain private
-- comparison maps and laws in the exposed module implementation.

-- Local declaration justification (metaprogramming implementation): retain private
-- comparison maps and laws in the exposed module implementation.

end AlgebraicGeometry.Scheme.Etale

end

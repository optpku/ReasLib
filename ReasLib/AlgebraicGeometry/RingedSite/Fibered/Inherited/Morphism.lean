/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Fibered.Inherited
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Morphism
public import ReasLib.CategoryTheory.Sites.Topos.Morphism

/-!
# Morphisms of Inherited Ringed Sites

This leaf constructs the ringed-site morphism induced by a strictly commuting
triangle of functors into a common ringed site.  The data construction is
generic; fibred-category applications obtain the required triangle from their
projection functors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory

namespace Functor

section

variable {S S' : Type u} [Category.{v} S] [Category.{v} S']

variable (u : S' ⥤ S) 

end

section

variable {S S' : Type u} [Category.{v} S] [Category.{v} S']

variable (u : S' ⥤ S) 

end

namespace inheritedProjectionRingedSiteHom

section

variable  {S : Type u} [Category.{v} S]

end

end inheritedProjectionRingedSiteHom

namespace inheritedRingedSiteHom

section

variable {S S' : Type u} [Category.{v} S] [Category.{v} S']

end

section

variable {S S' : Type u} [Category.{v} S] [Category.{v} S']

variable (f : S' ⥤ S) 

end

end inheritedRingedSiteHom

end Functor

end CategoryTheory

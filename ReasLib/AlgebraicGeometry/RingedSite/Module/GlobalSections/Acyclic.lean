/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Underlying
public import ReasLib.CategoryTheory.Sites.Cohomology.Acyclic

/-!
# Acyclic module sheaves and global sections

This leaf transports total acyclicity of the underlying abelian sheaf to the
module global-sections functor.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w z

namespace RingedSite.Hom.ModuleSections

variable  [UnivLE.{max u v, z}]

section Global

end Global

section Object

end Object

end RingedSite.Hom.ModuleSections

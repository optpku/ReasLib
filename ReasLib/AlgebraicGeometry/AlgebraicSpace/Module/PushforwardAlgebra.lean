/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.DirectImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine

/-!
# Pushforward as a module over the pushed-forward structure sheaf

A morphism `f : X ⟶ Y` of algebraic spaces induces the ring sheaf `A = f_* 𝒪_X` on the
small étale site of `Y`, together with the `A`-module-valued direct image of sheaves of
modules. For an affine morphism this restricts to an equivalence on quasi-coherent modules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

namespace Modules

end Modules

namespace QCoh

namespace pushforwardAsModule

end pushforwardAsModule

namespace pushforwardAsModule

end pushforwardAsModule

end QCoh

namespace Modules

end Modules

end AlgebraicGeometry.AlgebraicSpace

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.DirectImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact

/-!
# Quasi-coherent pushforward on algebraic spaces

Along a quasi-compact and quasi-separated morphism of algebraic spaces, module
pushforward preserves quasi-coherence and therefore restricts to a functor
`QCoh X ⥤ QCoh Y`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

namespace QCoh

namespace pushforward

end pushforward

namespace pushforward

end pushforward

end QCoh

namespace Modules

namespace pushforward

end pushforward

end Modules

end AlgebraicGeometry.AlgebraicSpace

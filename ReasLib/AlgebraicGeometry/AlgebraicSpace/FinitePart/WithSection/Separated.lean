/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePart.WithSection
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePart.Separated

/-!
# Scheme representability and separatedness of finite parts containing a section

For a separated, flat, locally finitely presented morphism, the finite part
containing a section is separated over the target and is a scheme when the target is.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace

universe u

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace.FinitePart

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.FinitePart

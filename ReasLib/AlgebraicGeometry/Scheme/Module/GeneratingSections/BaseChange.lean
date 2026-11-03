/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Generated
public import ReasLib.AlgebraicGeometry.Scheme.BaseChange.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-!
# Global generating sections under base change

Global generation of quasicoherent scheme modules is detected by faithfully flat affine base
change.
-/

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {A A' : Type u} [CommRing A] [CommRing A']
variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.Modules

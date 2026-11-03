/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Descent.Canonical
public import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Fpqc descent of quasi-coherent modules

Quasi-coherent modules satisfy effective descent along arbitrary fpqc covering
families of schemes.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry.Scheme.QCoh

variable {S : Scheme.{u}} {ι : Type v} {family : ι → Over S}

namespace canonicalFunctor

end canonicalFunctor

namespace DescentData

end DescentData

end AlgebraicGeometry.Scheme.QCoh

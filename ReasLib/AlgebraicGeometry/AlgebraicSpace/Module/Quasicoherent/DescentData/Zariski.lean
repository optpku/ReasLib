/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ZariskiPrecoverage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.DescentData.Canonical

/-!
# Zariski descent of quasi-coherent modules on algebraic spaces

Quasi-coherent modules on algebraic spaces satisfy effective descent along
Zariski covering families.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace

universe u v

namespace AlgebraicGeometry.AlgebraicSpace.QCoh

variable {I : Type v} {S : Scheme.{u}} {X : AlgebraicSpace S}

namespace DescentData

end DescentData

namespace canonicalFunctor

end canonicalFunctor

end AlgebraicGeometry.AlgebraicSpace.QCoh

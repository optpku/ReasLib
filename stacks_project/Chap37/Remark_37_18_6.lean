/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat.CodimensionZero.RelativeDimension
import StacksCheckRecall

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace Modules
namespace flatOverInCodimensionZero

/- Remark 37.18.6 (1): an integral source with generic-point residue-field
transcendence degree `d` has relative dimension `d` when it carries a finite-type
quasicoherent module of full support that is flat over the base in codimension zero. -/

/- Remark 37.18.6 (2): if the base is irreducible, the generic fibre is dense,
and all its irreducible components have dimension `d`, then a finite-type
quasicoherent module of full support that is flat over the base in codimension zero
forces the morphism to have relative dimension `d`. -/

end flatOverInCodimensionZero
end Modules
end Scheme
end AlgebraicGeometry

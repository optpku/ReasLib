/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Relative.Injectivity
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry
namespace Scheme.Modules.relativeAssassin

/- Lemma 38.23.1 (1): if a flat morphism `g : X' ⟶ X` over `S` covers the relative
associated points of a finite-type quasicoherent module `F` that is flat over `S`, then the
unit `F ⟶ g_* g^* F` is a monomorphism. -/

/- Lemma 38.23.1 (2): under the same hypotheses, after every base change `s : T ⟶ S`,
the unit for the base-changed module and morphism remains a monomorphism. -/

end Scheme.Modules.relativeAssassin
end AlgebraicGeometry

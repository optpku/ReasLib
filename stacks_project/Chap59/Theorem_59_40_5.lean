/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Small.Reconstruction
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry
open RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace Hom

/- Theorem 59.40.5 (1): every locally ringed morphism between the small étale topoi of
schemes is induced, up to compatible 2-isomorphism, by a unique scheme morphism. -/

/- Induced small étale topos morphisms are 2-isomorphic if and only if the scheme morphisms
coincide. -/

/- Theorem 59.40.5 (2): the assignment sending a scheme to its small étale locally ringed topos
is fully faithful with morphisms on the right taken up to 2-isomorphisms: a morphism of ringed
topoi is locally ringed if and only if it is uniquely 2-isomorphic to
`(Etale.Small.liftedRingedHom f).toToposHom` for a unique scheme morphism `f : X ⟶ Y`. -/

end Hom
end Scheme
end AlgebraicGeometry

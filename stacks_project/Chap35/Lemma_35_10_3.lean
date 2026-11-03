/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.SmallEtaleQuasicoherent
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.ObjectProperty
open AlgebraicGeometry
open scoped SheafOfModules.RingedSite

noncomputable section

universe u v w

namespace AlgebraicGeometry
namespace Scheme
namespace AssociatedModule
namespace SmallEtaleQuasicoherent

/- Lemma 35.10.3 (1): a coproduct of quasi-coherent modules on the small étale
site is quasi-coherent. -/

/- Lemma 35.10.3 (2): quasi-coherent modules on the small étale site are
closed under colimits of every universe-compatible shape. -/

/- Lemma 35.10.3 (3)-(4): quasi-coherent modules on the small étale site form
a weak Serre class, giving closure under kernels, cokernels, and every
short-exact two-out-of-three implication. -/

variable (S : Scheme.{u})

/- Lemma 35.10.3 (5): the tensor product of two quasi-coherent modules on the
small étale site is quasi-coherent. -/

/- Lemma 35.10.3 (6): internal Hom from a finitely presented module to a
quasi-coherent module on the small étale site is quasi-coherent. -/

end SmallEtaleQuasicoherent
end AssociatedModule
end Scheme
end AlgebraicGeometry

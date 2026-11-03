/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent.Closure
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Coherent.Category
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory Limits ObjectProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} (X : AlgebraicSpace S) [IsLocallyNoetherian X]

/- Lemma 69.12.3: coherent modules on a locally Noetherian algebraic space over a scheme
form an abelian category. The kernel and cokernel of every morphism between coherent modules
are coherent, and any extension of coherent modules is coherent. These closure properties
are packaged by the weak Serre class of coherent modules. -/

/- The kernel of a morphism between coherent modules is coherent. -/

/- The cokernel of a morphism between coherent modules is coherent. -/

/- In a short exact sequence of modules, coherence of the outer terms implies coherence of
the middle term. -/

/- Coherent modules form an abelian category. -/

end AlgebraicGeometry.AlgebraicSpace.Modules

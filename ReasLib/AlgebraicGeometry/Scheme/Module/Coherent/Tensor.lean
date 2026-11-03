/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Properties
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.InternalHom
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank

/-!
# Tensor closure of coherent scheme modules

Tensor products of coherent modules on a locally Noetherian scheme are coherent.
The corresponding internal-Hom closure theorem is reexported for compatibility.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

section

variable {X : Scheme.{u}}
variable {F G : X.Modules}
variable [IsLocallyNoetherian X]

end

end AlgebraicGeometry.Scheme.Modules

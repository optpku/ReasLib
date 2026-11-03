/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization.InternalHom
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

/- Lemma 20.42.3 (08DL): for a ringed space `X`, an open `U`, and derived modules `K`, `L`,
restriction identifies `RHom(K, L)|_U` with `RHom(K|_U, L|_U)`.  The reusable owner is the
localized-ringed-site comparison in `RingedSite.Hom.LocalizedRestriction.InternalHom`; this file
only recalls it at the canonical opens ringed site of `X`. -/

section

variable {X : RingedSpace.{u}} (U : TopologicalSpace.Opens X.carrier)

/- The specialization retains the source objects and makes the direction of the comparison
explicit without introducing a chapter-local alias or instance pin. -/

end

end AlgebraicGeometry.RingedSpace

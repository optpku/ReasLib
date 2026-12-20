/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-!
# Immersions into locally Noetherian schemes

An immersion into a locally Noetherian scheme is quasi-compact. Its source
is also locally Noetherian, since immersions are locally of finite type.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry

/-- An immersion into a locally Noetherian scheme is quasi-compact. -/
instance (priority := 100) quasiCompact_of_isImmersion_of_isLocallyNoetherian
    {Z X : Scheme.{u}} {f : Z ⟶ X} [IsImmersion f] [IsLocallyNoetherian X] :
    QuasiCompact f := by
  rw [← f.liftCoborder_ι]
  infer_instance

/-- The source of an immersion into a locally Noetherian scheme is locally Noetherian. -/
theorem IsLocallyNoetherian.of_isImmersion
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsImmersion f] [IsLocallyNoetherian Y] :
    IsLocallyNoetherian X :=
  LocallyOfFiniteType.isLocallyNoetherian f

end AlgebraicGeometry

/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Flat
public import ReasLib.Topology.ConnectedComponents.Set

/-!
# Canonical scheme structures on connected components

Each connected component of a scheme has unique ideal-sheaf data whose associated closed
immersion is flat and whose support is the given component. The canonical datum
`Scheme.connectedComponentIdeal` is the germ-vanishing ideal sheaf of the component.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme

/-- A connected component of a scheme, as a closed subset. -/
def connectedComponentCloseds (X : Scheme.{u}) (C : ConnectedComponents X) :
    TopologicalSpace.Closeds X :=
  ⟨C.set, by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
    rw [ConnectedComponents.set_coe]
    exact isClosed_connectedComponent⟩

/-- The canonical scheme structure on a connected component: the ideal sheaf of sections whose
germs vanish along the component. -/
noncomputable def connectedComponentIdeal (X : Scheme.{u}) (C : ConnectedComponents X) : X.IdealSheafData :=
  IdealSheafData.germVanishing C.set

end AlgebraicGeometry.Scheme

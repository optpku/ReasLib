/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.ConnectedComponents.Pullback

/-!
# Connected-components pullbacks

The cartesian pullback of `ConnectedComponents.mk : X → ConnectedComponents X`
along a continuous map `T → ConnectedComponents X`, realized as the equalizer
subtype of `X × T`.
-/

@[expose] public section

universe u v w

namespace ConnectedComponents

variable {X : Type u} {T : Type v} [TopologicalSpace X] [TopologicalSpace T]

#check (ConnectedComponents.pullback : C(T, ConnectedComponents X) → Type (max u v))

variable {f : C(T, ConnectedComponents X)}

#check (ConnectedComponents.pullback.fst : pullback f → X)

#check (ConnectedComponents.pullback.snd : pullback f → T)

#check (ConnectedComponents.pullback.comparison :
  ∀ {Y : Type w} [TopologicalSpace Y] {g : Y → X} {p : Y → T},
    (∀ y, mk (g y) = f (p y)) → Y → pullback f)

end ConnectedComponents

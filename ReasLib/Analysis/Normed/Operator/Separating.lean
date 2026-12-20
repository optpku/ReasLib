/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Bounded operators specified by components

When a family of maps separates the points of the target, it suffices to
prove linearity after each projection. The components may have different
codomains.
-/

@[expose] public section

namespace ContinuousLinearMap

variable {𝕜 X Y ι : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {Z : ι → Type*} [∀ i, SeminormedAddCommGroup (Z i)] [∀ i, NormedSpace 𝕜 (Z i)]
    (f : X → Y) (p : ∀ i, Y →L[𝕜] Z i)
    (hp : ∀ {x y}, (∀ i, p i x = p i y) → x = y)
    (A : ∀ i, X →L[𝕜] Z i) (hf : ∀ x i, p i (f x) = A i x)
    (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C * ‖x‖)

/-- Bundle a bounded function whose components are linear. -/
noncomputable def ofSeparating
    (f : X → Y) (p : ∀ i, Y →L[𝕜] Z i)
    (hp : ∀ {x y}, (∀ i, p i x = p i y) → x = y)
    (A : ∀ i, X →L[𝕜] Z i) (hf : ∀ x i, p i (f x) = A i x)
    (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C * ‖x‖) : X →L[𝕜] Y :=
  LinearMap.mkContinuous
    { toFun := f
      map_add' x y := hp fun i => by rw [hf, map_add, map_add, hf, hf]
      map_smul' c x := hp fun i => by rw [hf, map_smul, map_smul, hf, RingHom.id_apply] }
    C hC

@[simp] theorem ofSeparating_apply (x : X) :
    ofSeparating f p hp A hf C hC x = f x := rfl

end ContinuousLinearMap

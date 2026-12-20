/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Analysis.KurdykaLojasiewicz.Semialgebraic
import ReasLib.Analysis.KurdykaLojasiewicz.Isometry
import ReasLib.RingTheory.MvPolynomial.Semialgebraic.Operations

/-!
# The Kurdyka–Łojasiewicz property in finite Euclidean coordinates

A proper lower semicontinuous objective with semialgebraic finite graph has
the Kurdyka–Łojasiewicz property on a Euclidean space indexed by any finite
type. Relabeling the coordinates preserves semialgebraicity. A linear
isometric equivalence then transfers the property from coordinates indexed
by `Fin`.
-/

public section

namespace KurdykaLojasiewicz

/-- Relabeling Euclidean coordinates preserves semialgebraicity of the finite graph. -/
private lemma semialgebraicRelabel {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) {σ : EuclideanSpace ℝ κ → WithTop ℝ}
    (h : Function.isSemialgebraic (σ ∘ WithLp.toLp 2)) :
    Function.isSemialgebraic (σ ∘ LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e ∘ WithLp.toLp 2) := by
  have he (x : ι → ℝ) :
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e (WithLp.toLp 2 x) =
        WithLp.toLp 2 (x ∘ e.symm) := by
    rfl
  simpa only [Function.comp_apply, he, Function.comp_def] using
    (Function.isSemialgebraic_comp_coordinates h e.symm)

/-- A proper lower semicontinuous objective on any finite Euclidean coordinate space
satisfies the Kurdyka–Łojasiewicz property if its finite graph is semialgebraic in those
coordinates. -/
theorem isKL_of_semialgebraic_coordinates {ι : Type*} [Fintype ι]
    {σ : EuclideanSpace ℝ ι → WithTop ℝ} (hProper : WithTop.IsProper σ)
    (hLsc : LowerSemicontinuous σ) (hSemi : Function.isSemialgebraic (σ ∘ WithLp.toLp 2)) :
    IsKL σ := by
  let e := (Fintype.equivFin ι).symm
  let E := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  apply (isKL_comp_linearIsometryEquiv_iff E σ).mp
  have hp : WithTop.IsProper (σ ∘ E) := by
    obtain ⟨x, hx⟩ := hProper
    refine ⟨E.symm x, ?_⟩
    simpa only [Function.comp_apply, E.apply_symm_apply] using hx
  intro x hx
  obtain ⟨v, hv⟩ := hx
  have hDomain : x ∈ withTopEffectiveDomain (σ ∘ E) :=
    mem_withTopEffectiveDomain_iff.mpr (Subdifferential.mem_limitingOnDomain_iff.mp hv).1
  exact atOfSemialgebraic hp (hLsc.comp E.continuous) (semialgebraicRelabel e hSemi) hDomain

end KurdykaLojasiewicz

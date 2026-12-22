/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
-/
import Mathlib.Analysis.InnerProductSpace.SingularValues
import ReasLib.Analysis.Matrix.EuclideanAction
import ReasLib.Analysis.Matrix.SingularValues
import ReasLib.Analysis.Matrix.Spectrum
import ReasLib.Analysis.InnerProductSpace.OrthogonalProjection
import ReasLib.Analysis.InnerProductSpace.Rayleigh
import ReasLib.LinearAlgebra.FiniteDimensional.Submodule

/-!
# Courant–Fischer variational principles

This module gives Rayleigh and singular-quotient variational formulas indexed by subspace
dimension. It also develops the leading and trailing spans of a sorted orthonormal eigenbasis.

## Main results

* The eigenvalue at zero-based index `i` of a symmetric endomorphism is the Rayleigh max–min
  over subspaces of dimension `i + 1` and the Rayleigh min–max over subspaces of dimension
  `n - i`, where `n` is the ambient dimension.
* The corresponding formulas for a rectangular operator use the singular quotient and the
  dimension of its domain.
* The squared singular quotient is the Rayleigh quotient of the Gram operator.
-/

open Module

noncomputable section

/-! ## Spectral and Rayleigh endpoint principles for self-adjoint operators -/

namespace LinearMap

/-! ### Courant-Fischer quantities -/

variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/--
The supremum over `k`-dimensional subspaces of the infimum of the Rayleigh quotient on their
nonzero vectors. For the `k`th largest eigenvalue in one-based indexing, use dimension `k`.
-/
noncomputable def courantFischerMaxMin (T : E →ₗ[𝕜] E) (k : ℕ) : ℝ :=
  ⨆ U : { U : Submodule 𝕜 E // finrank 𝕜 U = k }, minRayleighQuotientOn T U

/--
The infimum over subspaces of dimension `k` of the supremum of the Rayleigh quotient on their
nonzero vectors. In dimension `n`, use subspace dimension `n - j + 1` for the `j`th largest
eigenvalue in one-based indexing.
-/
noncomputable def courantFischerMinMax (T : E →ₗ[𝕜] E) (k : ℕ) : ℝ :=
  ⨅ U : { U : Submodule 𝕜 E // finrank 𝕜 U = k }, maxRayleighQuotientOn T U

/--
The supremum of the Rayleigh infima over full-dimensional subspaces is the ambient Rayleigh infimum.
-/
theorem courantFischerMaxMin_finrank [FiniteDimensional 𝕜 E] [Nontrivial E]
    (T : E →ₗ[𝕜] E) :
    courantFischerMaxMin T (finrank 𝕜 E) =
      ⨅ x : { x : E // x ≠ 0 }, rayleighQuotient T x := by
  have hSubspaces : Nonempty { U : Submodule 𝕜 E // finrank 𝕜 U = finrank 𝕜 E } :=
    ⟨⟨⊤, by rw [finrank_top]⟩⟩
  unfold courantFischerMaxMin
  apply le_antisymm
  · refine (@ciSup_le _ _ _ hSubspaces) fun U => ?_
    change minRayleighQuotientOn T (U : Submodule 𝕜 E) ≤
      ⨅ x : { x : E // x ≠ 0 }, rayleighQuotient T x
    have hU : (U : Submodule 𝕜 E) = ⊤ :=
      Submodule.eq_top_of_finrank_eq U.property
    rw [hU, minRayleighQuotientOn_top]
  · have hbd :
        BddAbove (Set.range fun U : { U : Submodule 𝕜 E // finrank 𝕜 U = finrank 𝕜 E } =>
          minRayleighQuotientOn T U) := by
      refine ⟨⨅ x : { x : E // x ≠ 0 }, rayleighQuotient T x, ?_⟩
      rintro _ ⟨U, rfl⟩
      change minRayleighQuotientOn T (U : Submodule 𝕜 E) ≤
        ⨅ x : { x : E // x ≠ 0 }, rayleighQuotient T x
      have hU : (U : Submodule 𝕜 E) = ⊤ :=
        Submodule.eq_top_of_finrank_eq U.property
      rw [hU, minRayleighQuotientOn_top]
    simpa [minRayleighQuotientOn_top] using
      (le_ciSup hbd ⟨⊤, by rw [finrank_top]⟩)

/--
The infimum of the Rayleigh suprema over full-dimensional subspaces is the ambient Rayleigh supremum.
-/
theorem courantFischerMinMax_finrank [FiniteDimensional 𝕜 E] [Nontrivial E]
    (T : E →ₗ[𝕜] E) :
    courantFischerMinMax T (finrank 𝕜 E) =
      ⨆ x : { x : E // x ≠ 0 }, rayleighQuotient T x := by
  have hSubspaces : Nonempty { U : Submodule 𝕜 E // finrank 𝕜 U = finrank 𝕜 E } :=
    ⟨⟨⊤, by rw [finrank_top]⟩⟩
  unfold courantFischerMinMax
  apply le_antisymm
  · have hbd :
        BddBelow (Set.range fun U : { U : Submodule 𝕜 E // finrank 𝕜 U = finrank 𝕜 E } =>
          maxRayleighQuotientOn T U) := by
      refine ⟨⨆ x : { x : E // x ≠ 0 }, rayleighQuotient T x, ?_⟩
      rintro _ ⟨U, rfl⟩
      change (⨆ x : { x : E // x ≠ 0 }, rayleighQuotient T x) ≤
        maxRayleighQuotientOn T (U : Submodule 𝕜 E)
      have hU : (U : Submodule 𝕜 E) = ⊤ :=
        Submodule.eq_top_of_finrank_eq U.property
      rw [hU, maxRayleighQuotientOn_top]
    simpa [maxRayleighQuotientOn_top] using
      (ciInf_le hbd ⟨⊤, by rw [finrank_top]⟩)
  · refine (@le_ciInf _ _ _ hSubspaces) fun U => ?_
    change (⨆ x : { x : E // x ≠ 0 }, rayleighQuotient T x) ≤
      maxRayleighQuotientOn T (U : Submodule 𝕜 E)
    have hU : (U : Submodule 𝕜 E) = ⊤ :=
      Submodule.eq_top_of_finrank_eq U.property
    rw [hU, maxRayleighQuotientOn_top]

/-- The supremum of the Rayleigh infima over lines is the ambient Rayleigh supremum. -/
theorem courantFischerMaxMin_one [FiniteDimensional 𝕜 E] [Nontrivial E]
    (T : E →ₗ[𝕜] E) :
    courantFischerMaxMin T 1 =
      ⨆ x : { x : E // x ≠ 0 }, rayleighQuotient T x := by
  have hSubspaces : Nonempty { U : Submodule 𝕜 E // finrank 𝕜 U = 1 } := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨⟨𝕜 ∙ x, finrank_span_singleton hx⟩⟩
  have hAmbient : Nonempty { x : E // x ≠ 0 } := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨⟨x, hx⟩⟩
  unfold courantFischerMaxMin
  apply le_antisymm
  · refine (@ciSup_le _ _ _ hSubspaces) fun U => ?_
    obtain ⟨x, hxU, hx0, hspan_eq⟩ :=
      Submodule.exists_span_singleton_eq_of_finrank_eq_one (𝕜 := 𝕜) (E := E)
        (U : Submodule 𝕜 E) U.property
    rw [← hspan_eq, minRayleighQuotientOn_span_singleton T hx0]
    exact le_ciSup (bddAbove_range_rayleighQuotient T) ⟨x, hx0⟩
  · have hbd :
        BddAbove (Set.range fun U : { U : Submodule 𝕜 E // finrank 𝕜 U = 1 } =>
          minRayleighQuotientOn T U) := by
      refine ⟨⨆ x : { x : E // x ≠ 0 }, rayleighQuotient T x, ?_⟩
      rintro _ ⟨U, rfl⟩
      obtain ⟨x, hxU, hx0, hspan_eq⟩ :=
        Submodule.exists_span_singleton_eq_of_finrank_eq_one (𝕜 := 𝕜) (E := E) U U.property
      change minRayleighQuotientOn T (U : Submodule 𝕜 E) ≤
        ⨆ x : { x : E // x ≠ 0 }, rayleighQuotient T x
      rw [← hspan_eq, minRayleighQuotientOn_span_singleton T hx0]
      exact le_ciSup (bddAbove_range_rayleighQuotient T) ⟨x, hx0⟩
    refine (@ciSup_le _ _ _ hAmbient) fun x => ?_
    calc
      rayleighQuotient T (x : E) =
          minRayleighQuotientOn T (𝕜 ∙ (x : E)) := by
        rw [minRayleighQuotientOn_span_singleton T x.property]
      _ ≤ ⨆ U : { U : Submodule 𝕜 E // finrank 𝕜 U = 1 }, minRayleighQuotientOn T U := by
        exact le_ciSup hbd ⟨𝕜 ∙ (x : E), finrank_span_singleton x.property⟩

/-- The infimum of the Rayleigh suprema over lines is the ambient Rayleigh infimum. -/
theorem courantFischerMinMax_one [FiniteDimensional 𝕜 E] [Nontrivial E]
    (T : E →ₗ[𝕜] E) :
    courantFischerMinMax T 1 =
      ⨅ x : { x : E // x ≠ 0 }, rayleighQuotient T x := by
  have hSubspaces : Nonempty { U : Submodule 𝕜 E // finrank 𝕜 U = 1 } := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨⟨𝕜 ∙ x, finrank_span_singleton hx⟩⟩
  have hAmbient : Nonempty { x : E // x ≠ 0 } := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨⟨x, hx⟩⟩
  unfold courantFischerMinMax
  have hbd :
      BddBelow (Set.range fun U : { U : Submodule 𝕜 E // finrank 𝕜 U = 1 } =>
        maxRayleighQuotientOn T U) := by
    refine ⟨⨅ x : { x : E // x ≠ 0 }, rayleighQuotient T x, ?_⟩
    rintro _ ⟨U, rfl⟩
    obtain ⟨x, hxU, hx0, hspan_eq⟩ :=
      Submodule.exists_span_singleton_eq_of_finrank_eq_one (𝕜 := 𝕜) (E := E) U U.property
    change (⨅ x : { x : E // x ≠ 0 }, rayleighQuotient T x) ≤
      maxRayleighQuotientOn T (U : Submodule 𝕜 E)
    rw [← hspan_eq, maxRayleighQuotientOn_span_singleton T hx0]
    exact ciInf_le (bddBelow_range_rayleighQuotient T) ⟨x, hx0⟩
  apply le_antisymm
  · refine (@le_ciInf _ _ _ hAmbient) fun x => ?_
    calc
      (⨅ U : { U : Submodule 𝕜 E // finrank 𝕜 U = 1 }, maxRayleighQuotientOn T U) ≤
          maxRayleighQuotientOn T (𝕜 ∙ (x : E)) := by
        exact ciInf_le hbd ⟨𝕜 ∙ (x : E), finrank_span_singleton x.property⟩
      _ = rayleighQuotient T (x : E) := by
        rw [maxRayleighQuotientOn_span_singleton T x.property]
  · refine (@le_ciInf _ _ _ hSubspaces) fun U => ?_
    obtain ⟨x, hxU, hx0, hspan_eq⟩ :=
      Submodule.exists_span_singleton_eq_of_finrank_eq_one (𝕜 := 𝕜) (E := E)
        (U : Submodule 𝕜 E) U.property
    rw [← hspan_eq, maxRayleighQuotientOn_span_singleton T hx0]
    exact ciInf_le (bddBelow_range_rayleighQuotient T) ⟨x, hx0⟩

/-- The squared singular quotient is the Rayleigh quotient of the positive Gram operator `T†T`. -/
theorem sq_singularQuotient_eq_rayleighQuotient_adjoint_comp_self
    [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) (x : E) :
    singularQuotient T x ^ 2 =
      rayleighQuotient (LinearMap.adjoint T ∘ₗ T) x := by
  unfold singularQuotient rayleighQuotient
  rw [div_pow, LinearMap.comp_apply, LinearMap.adjoint_inner_left, inner_self_eq_norm_sq]

/--
The supremum over `k`-dimensional domain subspaces of the infimum of the singular quotient on
their nonzero vectors. For the `k`th largest singular value in one-based indexing, use dimension `k`.
-/
noncomputable def singularCourantFischerMaxMin (T : E →ₗ[𝕜] F) (k : ℕ) : ℝ :=
  ⨆ U : { U : Submodule 𝕜 E // finrank 𝕜 U = k }, minSingularQuotientOn T U

/--
The infimum over domain subspaces of dimension `k` of the supremum of the singular quotient on
their nonzero vectors. For domain dimension `n`, use subspace dimension `n - j + 1` for the
`j`th largest singular value in one-based indexing.
-/
noncomputable def singularCourantFischerMinMax (T : E →ₗ[𝕜] F) (k : ℕ) : ℝ :=
  ⨅ U : { U : Submodule 𝕜 E // finrank 𝕜 U = k }, maxSingularQuotientOn T U

/--
The supremum of the singular-quotient infima over full-dimensional domain subspaces is the
ambient singular-quotient infimum.
-/
theorem singularCourantFischerMaxMin_finrank [FiniteDimensional 𝕜 E] [Nontrivial E]
    (T : E →ₗ[𝕜] F) :
    singularCourantFischerMaxMin T (finrank 𝕜 E) =
      ⨅ x : { x : E // x ≠ 0 }, singularQuotient T x := by
  have hSubspaces : Nonempty { U : Submodule 𝕜 E // finrank 𝕜 U = finrank 𝕜 E } :=
    ⟨⟨⊤, by rw [finrank_top]⟩⟩
  unfold singularCourantFischerMaxMin
  apply le_antisymm
  · refine (@ciSup_le _ _ _ hSubspaces) fun U => ?_
    change minSingularQuotientOn T (U : Submodule 𝕜 E) ≤
      ⨅ x : { x : E // x ≠ 0 }, singularQuotient T x
    have hU : (U : Submodule 𝕜 E) = ⊤ :=
      Submodule.eq_top_of_finrank_eq U.property
    rw [hU, minSingularQuotientOn_top]
  · have hbd :
        BddAbove (Set.range fun U : { U : Submodule 𝕜 E // finrank 𝕜 U = finrank 𝕜 E } =>
          minSingularQuotientOn T U) := by
      refine ⟨⨅ x : { x : E // x ≠ 0 }, singularQuotient T x, ?_⟩
      rintro _ ⟨U, rfl⟩
      change minSingularQuotientOn T (U : Submodule 𝕜 E) ≤
        ⨅ x : { x : E // x ≠ 0 }, singularQuotient T x
      have hU : (U : Submodule 𝕜 E) = ⊤ :=
        Submodule.eq_top_of_finrank_eq U.property
      rw [hU, minSingularQuotientOn_top]
    simpa [minSingularQuotientOn_top] using
      (le_ciSup hbd ⟨⊤, by rw [finrank_top]⟩)

/--
The infimum of the singular-quotient suprema over full-dimensional domain subspaces is the
ambient singular-quotient supremum.
-/
theorem singularCourantFischerMinMax_finrank [FiniteDimensional 𝕜 E] [Nontrivial E]
    (T : E →ₗ[𝕜] F) :
    singularCourantFischerMinMax T (finrank 𝕜 E) =
      ⨆ x : { x : E // x ≠ 0 }, singularQuotient T x := by
  have hSubspaces : Nonempty { U : Submodule 𝕜 E // finrank 𝕜 U = finrank 𝕜 E } :=
    ⟨⟨⊤, by rw [finrank_top]⟩⟩
  unfold singularCourantFischerMinMax
  apply le_antisymm
  · have hbd :
        BddBelow (Set.range fun U : { U : Submodule 𝕜 E // finrank 𝕜 U = finrank 𝕜 E } =>
          maxSingularQuotientOn T U) := by
      refine ⟨⨆ x : { x : E // x ≠ 0 }, singularQuotient T x, ?_⟩
      rintro _ ⟨U, rfl⟩
      change (⨆ x : { x : E // x ≠ 0 }, singularQuotient T x) ≤
        maxSingularQuotientOn T (U : Submodule 𝕜 E)
      have hU : (U : Submodule 𝕜 E) = ⊤ :=
        Submodule.eq_top_of_finrank_eq U.property
      rw [hU, maxSingularQuotientOn_top]
    simpa [maxSingularQuotientOn_top] using
      (ciInf_le hbd ⟨⊤, by rw [finrank_top]⟩)
  · refine (@le_ciInf _ _ _ hSubspaces) fun U => ?_
    change (⨆ x : { x : E // x ≠ 0 }, singularQuotient T x) ≤
      maxSingularQuotientOn T (U : Submodule 𝕜 E)
    have hU : (U : Submodule 𝕜 E) = ⊤ :=
      Submodule.eq_top_of_finrank_eq U.property
    rw [hU, maxSingularQuotientOn_top]

/--
The supremum of the singular-quotient infima over lines is the ambient singular-quotient supremum.
-/
theorem singularCourantFischerMaxMin_one [FiniteDimensional 𝕜 E] [Nontrivial E]
    (T : E →ₗ[𝕜] F) :
    singularCourantFischerMaxMin T 1 =
      ⨆ x : { x : E // x ≠ 0 }, singularQuotient T x := by
  have hSubspaces : Nonempty { U : Submodule 𝕜 E // finrank 𝕜 U = 1 } := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨⟨𝕜 ∙ x, finrank_span_singleton hx⟩⟩
  have hAmbient : Nonempty { x : E // x ≠ 0 } := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨⟨x, hx⟩⟩
  unfold singularCourantFischerMaxMin
  apply le_antisymm
  · refine (@ciSup_le _ _ _ hSubspaces) fun U => ?_
    obtain ⟨x, hxU, hx0, hspan_eq⟩ :=
      Submodule.exists_span_singleton_eq_of_finrank_eq_one (𝕜 := 𝕜) (E := E)
        (U : Submodule 𝕜 E) U.property
    rw [← hspan_eq, minSingularQuotientOn_span_singleton T hx0]
    exact le_ciSup (bddAbove_range_singularQuotient T) ⟨x, hx0⟩
  · have hbd :
        BddAbove (Set.range fun U : { U : Submodule 𝕜 E // finrank 𝕜 U = 1 } =>
          minSingularQuotientOn T U) := by
      refine ⟨⨆ x : { x : E // x ≠ 0 }, singularQuotient T x, ?_⟩
      rintro _ ⟨U, rfl⟩
      obtain ⟨x, hxU, hx0, hspan_eq⟩ :=
        Submodule.exists_span_singleton_eq_of_finrank_eq_one (𝕜 := 𝕜) (E := E) U U.property
      change minSingularQuotientOn T (U : Submodule 𝕜 E) ≤
        ⨆ x : { x : E // x ≠ 0 }, singularQuotient T x
      rw [← hspan_eq, minSingularQuotientOn_span_singleton T hx0]
      exact le_ciSup (bddAbove_range_singularQuotient T) ⟨x, hx0⟩
    refine (@ciSup_le _ _ _ hAmbient) fun x => ?_
    calc
      singularQuotient T (x : E) =
          minSingularQuotientOn T (𝕜 ∙ (x : E)) := by
        rw [minSingularQuotientOn_span_singleton T x.property]
      _ ≤ ⨆ U : { U : Submodule 𝕜 E // finrank 𝕜 U = 1 }, minSingularQuotientOn T U := by
        exact le_ciSup hbd ⟨𝕜 ∙ (x : E), finrank_span_singleton x.property⟩

/--
The infimum of the singular-quotient suprema over lines is the ambient singular-quotient infimum.
-/
theorem singularCourantFischerMinMax_one [FiniteDimensional 𝕜 E] [Nontrivial E]
    (T : E →ₗ[𝕜] F) :
    singularCourantFischerMinMax T 1 =
      ⨅ x : { x : E // x ≠ 0 }, singularQuotient T x := by
  have hSubspaces : Nonempty { U : Submodule 𝕜 E // finrank 𝕜 U = 1 } := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨⟨𝕜 ∙ x, finrank_span_singleton hx⟩⟩
  have hAmbient : Nonempty { x : E // x ≠ 0 } := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨⟨x, hx⟩⟩
  unfold singularCourantFischerMinMax
  have hbd :
      BddBelow (Set.range fun U : { U : Submodule 𝕜 E // finrank 𝕜 U = 1 } =>
        maxSingularQuotientOn T U) := by
    refine ⟨⨅ x : { x : E // x ≠ 0 }, singularQuotient T x, ?_⟩
    rintro _ ⟨U, rfl⟩
    obtain ⟨x, hxU, hx0, hspan_eq⟩ :=
      Submodule.exists_span_singleton_eq_of_finrank_eq_one (𝕜 := 𝕜) (E := E) U U.property
    change (⨅ x : { x : E // x ≠ 0 }, singularQuotient T x) ≤
      maxSingularQuotientOn T (U : Submodule 𝕜 E)
    rw [← hspan_eq, maxSingularQuotientOn_span_singleton T hx0]
    exact ciInf_le (bddBelow_range_singularQuotient T) ⟨x, hx0⟩
  apply le_antisymm
  · refine (@le_ciInf _ _ _ hAmbient) fun x => ?_
    calc
      (⨅ U : { U : Submodule 𝕜 E // finrank 𝕜 U = 1 }, maxSingularQuotientOn T U) ≤
          maxSingularQuotientOn T (𝕜 ∙ (x : E)) := by
        exact ciInf_le hbd ⟨𝕜 ∙ (x : E), finrank_span_singleton x.property⟩
      _ = singularQuotient T (x : E) := by
        rw [maxSingularQuotientOn_span_singleton T x.property]
  · refine (@le_ciInf _ _ _ hSubspaces) fun U => ?_
    obtain ⟨x, hxU, hx0, hspan_eq⟩ :=
      Submodule.exists_span_singleton_eq_of_finrank_eq_one (𝕜 := 𝕜) (E := E)
        (U : Submodule 𝕜 E) U.property
    rw [← hspan_eq, maxSingularQuotientOn_span_singleton T hx0]
    exact ciInf_le (bddBelow_range_singularQuotient T) ⟨x, hx0⟩

/-! ### Endpoint spectral facts -/

namespace IsSymmetric

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E] {T : E →ₗ[𝕜] E}

/--
The span of the first `k` vectors in the orthonormal eigenbasis ordered by decreasing eigenvalues.
-/
noncomputable def leadingEigenSubspace {n k : ℕ} (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) (hk : k ≤ n) : Submodule 𝕜 E :=
  Submodule.span 𝕜
    (Set.range fun i : Fin k => hT.eigenvectorBasis hn (Fin.castLE hk i))

/-- The eigenbasis vectors used to define `leadingEigenSubspace` belong to it. -/
theorem eigenvectorBasis_mem_leadingEigenSubspace {n k : ℕ} (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) (hk : k ≤ n) (i : Fin k) :
    hT.eigenvectorBasis hn (Fin.castLE hk i) ∈ hT.leadingEigenSubspace hn hk :=
  Submodule.subset_span ⟨i, rfl⟩

/-- The leading spectral subspace has the requested dimension. -/
theorem finrank_leadingEigenSubspace {n k : ℕ} (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) (hk : k ≤ n) :
    finrank 𝕜 (hT.leadingEigenSubspace hn hk) = k := by
  unfold leadingEigenSubspace
  rw [finrank_span_eq_card]
  · simp
  · exact (hT.eigenvectorBasis hn).toBasis.linearIndependent.comp
      (fun i : Fin k => Fin.castLE hk i) (Fin.castLE_injective hk)

/--
The span of the orthonormal eigenbasis vectors from zero-based index `i` through the end,
inclusive, in decreasing eigenvalue order.
-/
noncomputable def trailingEigenSubspace {n : ℕ} (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) (i : Fin n) : Submodule 𝕜 E :=
  Submodule.span 𝕜
    (Set.range fun j : Fin (n - i.1) =>
      hT.eigenvectorBasis hn (Fin.natAdd_castLEEmb (Nat.sub_le n i.1) j))

/-- The eigenbasis vectors used to define `trailingEigenSubspace` belong to it. -/
theorem eigenvectorBasis_mem_trailingEigenSubspace {n : ℕ} (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) (i : Fin n) (j : Fin (n - i.1)) :
    hT.eigenvectorBasis hn (Fin.natAdd_castLEEmb (Nat.sub_le n i.1) j) ∈
      hT.trailingEigenSubspace hn i :=
  Submodule.subset_span ⟨j, rfl⟩

/-- The trailing spectral subspace has dimension `n - i`. -/
theorem finrank_trailingEigenSubspace {n : ℕ} (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) (i : Fin n) :
    finrank 𝕜 (hT.trailingEigenSubspace hn i) = n - i.1 := by
  unfold trailingEigenSubspace
  rw [finrank_span_eq_card]
  · simp
  · exact (hT.eigenvectorBasis hn).toBasis.linearIndependent.comp
      (fun j : Fin (n - i.1) => Fin.natAdd_castLEEmb (Nat.sub_le n i.1) j)
      (Fin.natAdd_castLEEmb (Nat.sub_le n i.1)).injective

/--
Every `(i + 1)`-dimensional subspace has a nonzero vector in common with the spectral subspace
spanned by the eigenbasis vectors from index `i` onward.
-/
theorem exists_ne_zero_mem_inf_trailingEigenSubspace_of_finrank_eq_succ {n : ℕ}
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n) (i : Fin n)
    (U : Submodule 𝕜 E) (hU : finrank 𝕜 U = i.1 + 1) :
    ∃ x : E, x ∈ U ∧ x ∈ hT.trailingEigenSubspace hn i ∧ x ≠ 0 := by
  refine Submodule.exists_ne_zero_mem_inf_of_finrank_lt_add_finrank U
    (hT.trailingEigenSubspace hn i) ?_
  rw [hn, hU, hT.finrank_trailingEigenSubspace hn i]
  omega

/--
Every `(n - i)`-dimensional subspace has a nonzero vector in common with the spectral subspace
spanned by the eigenbasis vectors up to and including index `i`.
-/
theorem exists_ne_zero_mem_inf_leadingEigenSubspace_of_finrank_eq_sub {n : ℕ}
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n) (i : Fin n)
    (U : Submodule 𝕜 E) (hU : finrank 𝕜 U = n - i.1) :
    ∃ x : E, x ∈ U ∧ x ∈ hT.leadingEigenSubspace hn (Nat.succ_le_of_lt i.2) ∧ x ≠ 0 := by
  refine Submodule.exists_ne_zero_mem_inf_of_finrank_lt_add_finrank U
    (hT.leadingEigenSubspace hn (Nat.succ_le_of_lt i.2)) ?_
  rw [hn, hU, hT.finrank_leadingEigenSubspace hn (Nat.succ_le_of_lt i.2)]
  omega

/-- The eigenvalues at indices up to and including `i` are at least the eigenvalue at `i`. -/
theorem eigenvalues_le_leadingEigenSubspace_index {n : ℕ} (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) (i : Fin n) (j : Fin (i.1 + 1)) :
    hT.eigenvalues hn i ≤
      hT.eigenvalues hn (Fin.castLE (Nat.succ_le_of_lt i.2) j) := by
  have hji : Fin.castLE (Nat.succ_le_of_lt i.2) j ≤ i := by
    exact Nat.lt_succ_iff.mp j.2
  exact hT.eigenvalues_antitone hn hji

/-- The eigenvalues at indices from `i` onward are at most the eigenvalue at `i`. -/
theorem eigenvalues_trailingEigenSubspace_index_le {n : ℕ} (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) (i : Fin n) (j : Fin (n - i.1)) :
    hT.eigenvalues hn (Fin.natAdd_castLEEmb (Nat.sub_le n i.1) j) ≤
      hT.eigenvalues hn i := by
  have hij : i ≤ (Fin.natAdd_castLEEmb (Nat.sub_le n i.1) j : Fin n) := by
    change i.1 ≤ (Fin.natAdd_castLEEmb (Nat.sub_le n i.1) j : Fin n).1
    simp [Fin.natAdd_castLEEmb]
    omega
  exact hT.eigenvalues_antitone hn hij

/--
In an orthonormal eigenbasis of a symmetric operator `T`, the Rayleigh numerator `Re <Tx, x>`
is the eigenvalue-weighted sum of the squared coordinate magnitudes of `x`.
-/
theorem re_inner_apply_self_eq_sum_eigenvalues_mul_norm_sq_repr {n : ℕ}
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n) (x : E) :
    RCLike.re (inner 𝕜 (T x) x) =
      ∑ i : Fin n, hT.eigenvalues hn i * ‖(hT.eigenvectorBasis hn).repr x i‖ ^ 2 := by
  let b := hT.eigenvectorBasis hn
  calc
    RCLike.re (inner 𝕜 (T x) x) =
        RCLike.re (∑ i : Fin n, inner 𝕜 (T x) (b i) * inner 𝕜 (b i) x) := by
      rw [OrthonormalBasis.sum_inner_mul_inner b]
    _ = ∑ i : Fin n, hT.eigenvalues hn i * ‖b.repr x i‖ ^ 2 := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hT x (b i), hT.apply_eigenvectorBasis hn i, inner_smul_right]
      rw [mul_assoc, RCLike.re_ofReal_mul]
      rw [inner_mul_symm_re_eq_norm]
      rw [norm_mul, OrthonormalBasis.repr_apply_apply]
      rw [← inner_conj_symm x (b i), RCLike.norm_conj]
      ring

/--
Parseval identity in the self-adjoint eigenbasis, stated with the same coordinates used in the
Rayleigh-numerator expansion.
-/
theorem norm_sq_eq_sum_norm_sq_repr {n : ℕ} (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) (x : E) :
    ‖x‖ ^ 2 = ∑ i : Fin n, ‖(hT.eigenvectorBasis hn).repr x i‖ ^ 2 := by
  let b := hT.eigenvectorBasis hn
  calc
    ‖x‖ ^ 2 = ‖b.repr x‖ ^ 2 := by
      rw [b.repr.norm_map]
    _ = ∑ i : Fin n, ‖b.repr x i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]

/--
Vectors in the leading spectral subspace have zero eigenbasis coordinates from index `k` onward.
-/
theorem eigenvectorBasis_repr_eq_zero_of_mem_leadingEigenSubspace {n k : ℕ}
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n) (hk : k ≤ n)
    {j : Fin n} (hj : k ≤ j.1) {x : E}
    (hx : x ∈ hT.leadingEigenSubspace hn hk) :
    (hT.eigenvectorBasis hn).repr x j = 0 := by
  rw [OrthonormalBasis.repr_apply_apply]
  let b := hT.eigenvectorBasis hn
  change inner 𝕜 (b j) x = 0
  exact Submodule.span_induction
    (p := fun y _ => inner 𝕜 (b j) y = 0)
    (s := Set.range fun i : Fin k => hT.eigenvectorBasis hn (Fin.castLE hk i))
    (fun y hy => by
      rcases hy with ⟨i, rfl⟩
      have hne : j ≠ Fin.castLE hk i := by
        intro h
        have hlt : j.1 < k := by
          simp [h, i.2]
        omega
      simpa [b] using b.inner_eq_zero hne)
    (by simp)
    (fun y z hy hz hiy hiz => by simp [inner_add_right, hiy, hiz])
    (fun a y hy hiy => by rw [inner_smul_right, hiy, mul_zero])
    (by simpa [leadingEigenSubspace] using hx)

/-- Vectors in the trailing spectral subspace have zero eigenbasis coordinates before index `i`. -/
theorem eigenvectorBasis_repr_eq_zero_of_mem_trailingEigenSubspace {n : ℕ}
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n) (i : Fin n)
    {j : Fin n} (hj : j.1 < i.1) {x : E}
    (hx : x ∈ hT.trailingEigenSubspace hn i) :
    (hT.eigenvectorBasis hn).repr x j = 0 := by
  rw [OrthonormalBasis.repr_apply_apply]
  let b := hT.eigenvectorBasis hn
  change inner 𝕜 (b j) x = 0
  exact Submodule.span_induction
    (p := fun y _ => inner 𝕜 (b j) y = 0)
    (s := Set.range fun l : Fin (n - i.1) =>
      hT.eigenvectorBasis hn (Fin.natAdd_castLEEmb (Nat.sub_le n i.1) l))
    (fun y hy => by
      rcases hy with ⟨l, rfl⟩
      have hne : j ≠ (Fin.natAdd_castLEEmb (Nat.sub_le n i.1) l : Fin n) := by
        intro h
        have hval := congrArg Fin.val h
        simp [Fin.natAdd_castLEEmb] at hval
        omega
      simpa [b] using b.inner_eq_zero hne)
    (by simp)
    (fun y z hy hz hiy hiz => by simp [inner_add_right, hiy, hiz])
    (fun a y hy hiy => by rw [inner_smul_right, hiy, mul_zero])
    (by simpa [trailingEigenSubspace] using hx)

/--
If all coordinates before the cutoff vanish in the sorted eigenbasis, then the vector lies in the
trailing eigenspace from that cutoff.
-/
theorem mem_trailingEigenSubspace_of_repr_eq_zero_lt
    {S : E →ₗ[𝕜] E} (hS : S.IsSymmetric) {n : ℕ} (hn : finrank 𝕜 E = n) (i : Fin n)
    {x : E} (hzero : ∀ j : Fin n, j.1 < i.1 → (hS.eigenvectorBasis hn).repr x j = 0) :
    x ∈ hS.trailingEigenSubspace hn i := by
  let b := hS.eigenvectorBasis hn
  have hsupp : ↑(b.toBasis.repr x).support ⊆ {j : Fin n | i.1 ≤ j.1} := by
    intro j hj
    by_contra hjlt
    have hzero' : b.toBasis.repr x j = 0 := by
      rw [b.coe_toBasis_repr_apply]
      exact hzero j (Nat.lt_of_not_ge hjlt)
    exact (Finsupp.mem_support_iff.mp hj) hzero'
  have hxspan : x ∈ Submodule.span 𝕜 (b '' {j : Fin n | i.1 ≤ j.1}) :=
    (b.toBasis.mem_span_image (s := {j : Fin n | i.1 ≤ j.1})).2 hsupp
  unfold trailingEigenSubspace
  refine (Submodule.span_mono ?_) hxspan
  rintro y ⟨j, hj, rfl⟩
  have hjrange : j ∈ Set.range (Fin.natAdd_castLEEmb (Nat.sub_le n i.1)) := by
    rw [Fin.range_natAdd_castLEEmb]
    change n - (n - i.1) ≤ j.1
    rw [Nat.sub_sub_self (Nat.le_of_lt i.2)]
    exact hj
  rcases hjrange with ⟨l, rfl⟩
  exact ⟨l, rfl⟩

/--
The orthogonal complement of the span of the first `i` eigenbasis vectors lies in the trailing
eigenspace starting at index `i`.
-/
theorem leadingEigenSubspace_orthogonal_le_trailingEigenSubspace
    {S : E →ₗ[𝕜] E} (hS : S.IsSymmetric) {n : ℕ} (hn : finrank 𝕜 E = n) (i : Fin n) :
    (hS.leadingEigenSubspace hn (Nat.le_of_lt i.2))ᗮ ≤ hS.trailingEigenSubspace hn i := by
  intro x hx
  refine hS.mem_trailingEigenSubspace_of_repr_eq_zero_lt hn i ?_
  intro j hj
  rw [OrthonormalBasis.repr_apply_apply]
  let L : Submodule 𝕜 E := hS.leadingEigenSubspace hn (Nat.le_of_lt i.2)
  have hmem : hS.eigenvectorBasis hn j ∈ L := by
    let jj : Fin i.1 := ⟨j.1, hj⟩
    have hcast : Fin.castLE (Nat.le_of_lt i.2) jj = j := by
      ext
      simp [jj]
    simpa [L, hcast] using
      hS.eigenvectorBasis_mem_leadingEigenSubspace hn (Nat.le_of_lt i.2) jj
  exact (L.mem_orthogonal x).mp hx (hS.eigenvectorBasis hn j) hmem

/--
Every nonzero vector in the leading spectral subspace through index `i` has Rayleigh quotient
at least the eigenvalue at `i`.
-/
theorem eigenvalues_le_rayleighQuotient_of_mem_leadingEigenSubspace {n : ℕ}
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n) (i : Fin n)
    {x : E} (hx : x ∈ hT.leadingEigenSubspace hn (Nat.succ_le_of_lt i.2))
    (hx0 : x ≠ 0) :
    hT.eigenvalues hn i ≤ LinearMap.rayleighQuotient T x := by
  let b := hT.eigenvectorBasis hn
  have hnorm_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
  have hsum :
      hT.eigenvalues hn i * ‖x‖ ^ 2 ≤ RCLike.re (inner 𝕜 (T x) x) := by
    calc
      hT.eigenvalues hn i * ‖x‖ ^ 2 =
          hT.eigenvalues hn i * ∑ j : Fin n, ‖b.repr x j‖ ^ 2 := by
        rw [hT.norm_sq_eq_sum_norm_sq_repr hn x]
      _ = ∑ j : Fin n, hT.eigenvalues hn i * ‖b.repr x j‖ ^ 2 := by
        rw [Finset.mul_sum]
      _ ≤ ∑ j : Fin n, hT.eigenvalues hn j * ‖b.repr x j‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hji : j ≤ i
        · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn hji) (sq_nonneg _)
        · have hj : i.1 + 1 ≤ j.1 := by
            change ¬j.1 ≤ i.1 at hji
            omega
          have hsupp : b.repr x j = 0 :=
            hT.eigenvectorBasis_repr_eq_zero_of_mem_leadingEigenSubspace hn
              (Nat.succ_le_of_lt i.2) hj hx
          simp [hsupp]
      _ = RCLike.re (inner 𝕜 (T x) x) := by
        rw [← hT.re_inner_apply_self_eq_sum_eigenvalues_mul_norm_sq_repr hn x]
  unfold LinearMap.rayleighQuotient
  exact (le_div_iff₀ hnorm_pos).2 hsum

/--
Every nonzero vector in the trailing spectral subspace starting at index `i` has Rayleigh
quotient at most the eigenvalue at `i`.
-/
theorem rayleighQuotient_le_eigenvalues_of_mem_trailingEigenSubspace {n : ℕ}
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n) (i : Fin n)
    {x : E} (hx : x ∈ hT.trailingEigenSubspace hn i) (hx0 : x ≠ 0) :
    LinearMap.rayleighQuotient T x ≤ hT.eigenvalues hn i := by
  let b := hT.eigenvectorBasis hn
  have hnorm_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
  have hsum :
      RCLike.re (inner 𝕜 (T x) x) ≤ hT.eigenvalues hn i * ‖x‖ ^ 2 := by
    calc
      RCLike.re (inner 𝕜 (T x) x) =
          ∑ j : Fin n, hT.eigenvalues hn j * ‖b.repr x j‖ ^ 2 := by
        rw [hT.re_inner_apply_self_eq_sum_eigenvalues_mul_norm_sq_repr hn x]
      _ ≤ ∑ j : Fin n, hT.eigenvalues hn i * ‖b.repr x j‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hij : i ≤ j
        · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn hij) (sq_nonneg _)
        · have hj : j.1 < i.1 := by
            change ¬i.1 ≤ j.1 at hij
            omega
          have hsupp : b.repr x j = 0 :=
            hT.eigenvectorBasis_repr_eq_zero_of_mem_trailingEigenSubspace hn i hj hx
          simp [hsupp]
      _ = hT.eigenvalues hn i * ∑ j : Fin n, ‖b.repr x j‖ ^ 2 := by
        rw [Finset.mul_sum]
      _ = hT.eigenvalues hn i * ‖x‖ ^ 2 := by
        rw [hT.norm_sq_eq_sum_norm_sq_repr hn x]
  unfold LinearMap.rayleighQuotient
  exact (div_le_iff₀ hnorm_pos).2 hsum

/--
The eigenvalue at zero-based index `i` in decreasing order is the supremum of the Rayleigh
infima over `(i + 1)`-dimensional subspaces.
-/
theorem eigenvalues_eq_courantFischerMaxMin_succ {n : ℕ}
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n) (i : Fin n) :
    hT.eigenvalues hn i = LinearMap.courantFischerMaxMin T (i.1 + 1) := by
  let L : Submodule 𝕜 E := hT.leadingEigenSubspace hn (Nat.succ_le_of_lt i.2)
  have hLdim : finrank 𝕜 L = i.1 + 1 := by
    simpa [L] using hT.finrank_leadingEigenSubspace hn (Nat.succ_le_of_lt i.2)
  have hLmem : hT.eigenvectorBasis hn i ∈ L := by
    let ii : Fin (i.1 + 1) := ⟨i.1, Nat.lt_succ_self i.1⟩
    have hcast : Fin.castLE (Nat.succ_le_of_lt i.2) ii = i := by
      ext
      simp [ii]
    simpa [L, hcast] using
      hT.eigenvectorBasis_mem_leadingEigenSubspace hn (Nat.succ_le_of_lt i.2) ii
  have hb0 : hT.eigenvectorBasis hn i ≠ 0 := by
    simpa using (hT.eigenvectorBasis hn).toBasis.ne_zero i
  have hSubspace : Nonempty { x : L // (x : E) ≠ 0 } :=
    ⟨⟨⟨hT.eigenvectorBasis hn i, hLmem⟩, hb0⟩⟩
  have hSubspaces : Nonempty { U : Submodule 𝕜 E // finrank 𝕜 U = i.1 + 1 } :=
    ⟨⟨L, hLdim⟩⟩
  have hbd :
      BddAbove (Set.range fun U : { U : Submodule 𝕜 E // finrank 𝕜 U = i.1 + 1 } =>
        LinearMap.minRayleighQuotientOn T (U : Submodule 𝕜 E)) := by
    refine ⟨‖T.toContinuousLinearMap‖, ?_⟩
    rintro _ ⟨U, rfl⟩
    have hUpos : 0 < finrank 𝕜 (U : Submodule 𝕜 E) := by
      rw [U.property]
      omega
    obtain ⟨x, hxU, hx0⟩ := (Submodule.ne_bot_iff (U : Submodule 𝕜 E)).mp
      (Submodule.one_le_finrank_iff.mp hUpos)
    calc
      LinearMap.minRayleighQuotientOn T (U : Submodule 𝕜 E) ≤
          LinearMap.rayleighQuotient T (x : E) :=
        LinearMap.minRayleighQuotientOn_le_of_mem T hxU hx0
      _ ≤ ‖T.toContinuousLinearMap‖ := by
        rw [T.rayleighQuotient_toContinuousLinearMap (x : E)]
        exact le_trans (le_abs_self _)
          (T.toContinuousLinearMap.rayleighQuotient_le_norm (x : E))
  apply le_antisymm
  · calc
      hT.eigenvalues hn i ≤ LinearMap.minRayleighQuotientOn T L := by
        unfold LinearMap.minRayleighQuotientOn
        exact (@le_ciInf _ _ _ hSubspace) fun x =>
          hT.eigenvalues_le_rayleighQuotient_of_mem_leadingEigenSubspace hn i
            x.val.property x.property
      _ ≤ LinearMap.courantFischerMaxMin T (i.1 + 1) := by
        unfold LinearMap.courantFischerMaxMin
        exact le_ciSup hbd ⟨L, hLdim⟩
  · unfold LinearMap.courantFischerMaxMin
    refine (@ciSup_le _ _ _ hSubspaces) fun U => ?_
    obtain ⟨x, hxU, hxTrailing, hx0⟩ :=
      hT.exists_ne_zero_mem_inf_trailingEigenSubspace_of_finrank_eq_succ hn i U U.property
    exact (LinearMap.minRayleighQuotientOn_le_of_mem T hxU hx0).trans
      (hT.rayleighQuotient_le_eigenvalues_of_mem_trailingEigenSubspace hn i hxTrailing hx0)

/--
The eigenvalue at zero-based index `i` in decreasing order is the infimum of the Rayleigh
suprema over `(n - i)`-dimensional subspaces.
-/
theorem eigenvalues_eq_courantFischerMinMax_sub {n : ℕ}
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n) (i : Fin n) :
    hT.eigenvalues hn i = LinearMap.courantFischerMinMax T (n - i.1) := by
  let R : Submodule 𝕜 E := hT.trailingEigenSubspace hn i
  have hRdim : finrank 𝕜 R = n - i.1 := by
    simpa [R] using hT.finrank_trailingEigenSubspace hn i
  have hpos : 0 < n - i.1 := Nat.sub_pos_of_lt i.2
  have hRmem : hT.eigenvectorBasis hn i ∈ R := by
    let j0 : Fin (n - i.1) := ⟨0, hpos⟩
    have hcast :
        (Fin.natAdd_castLEEmb (Nat.sub_le n i.1) j0 : Fin n) = i := by
      ext
      simp [Fin.natAdd_castLEEmb, j0]
      omega
    simpa [R, hcast] using hT.eigenvectorBasis_mem_trailingEigenSubspace hn i j0
  have hb0 : hT.eigenvectorBasis hn i ≠ 0 := by
    simpa using (hT.eigenvectorBasis hn).toBasis.ne_zero i
  have hSubspace : Nonempty { x : R // (x : E) ≠ 0 } :=
    ⟨⟨⟨hT.eigenvectorBasis hn i, hRmem⟩, hb0⟩⟩
  have hSubspaces : Nonempty { U : Submodule 𝕜 E // finrank 𝕜 U = n - i.1 } :=
    ⟨⟨R, hRdim⟩⟩
  have hbd :
      BddBelow (Set.range fun U : { U : Submodule 𝕜 E // finrank 𝕜 U = n - i.1 } =>
        LinearMap.maxRayleighQuotientOn T (U : Submodule 𝕜 E)) := by
    refine ⟨-‖T.toContinuousLinearMap‖, ?_⟩
    rintro _ ⟨U, rfl⟩
    have hUpos : 0 < finrank 𝕜 (U : Submodule 𝕜 E) := by
      rw [U.property]
      omega
    obtain ⟨x, hxU, hx0⟩ := (Submodule.ne_bot_iff (U : Submodule 𝕜 E)).mp
      (Submodule.one_le_finrank_iff.mp hUpos)
    calc
      -‖T.toContinuousLinearMap‖ ≤ LinearMap.rayleighQuotient T (x : E) := by
        rw [T.rayleighQuotient_toContinuousLinearMap (x : E)]
        have h := T.toContinuousLinearMap.rayleighQuotient_le_norm (x : E)
        exact neg_le.mp (le_trans (neg_le_abs _) h)
      _ ≤ LinearMap.maxRayleighQuotientOn T (U : Submodule 𝕜 E) :=
        LinearMap.le_maxRayleighQuotientOn_of_mem T hxU hx0
  apply le_antisymm
  · unfold LinearMap.courantFischerMinMax
    refine (@le_ciInf _ _ _ hSubspaces) fun U => ?_
    obtain ⟨x, hxU, hxLeading, hx0⟩ :=
      hT.exists_ne_zero_mem_inf_leadingEigenSubspace_of_finrank_eq_sub hn i U U.property
    exact (hT.eigenvalues_le_rayleighQuotient_of_mem_leadingEigenSubspace hn i hxLeading hx0).trans
      (LinearMap.le_maxRayleighQuotientOn_of_mem T hxU hx0)
  · unfold LinearMap.courantFischerMinMax
    calc
      (⨅ U : { U : Submodule 𝕜 E // finrank 𝕜 U = n - i.1 },
          LinearMap.maxRayleighQuotientOn T (U : Submodule 𝕜 E)) ≤
          LinearMap.maxRayleighQuotientOn T R := by
        exact ciInf_le hbd ⟨R, hRdim⟩
      _ ≤ hT.eigenvalues hn i := by
        unfold LinearMap.maxRayleighQuotientOn
        exact (@ciSup_le _ _ _ hSubspace) fun x =>
          hT.rayleighQuotient_le_eigenvalues_of_mem_trailingEigenSubspace hn i
            x.val.property x.property

/-- Eigenvectors in the sorted orthonormal eigenbasis attain their eigenvalues as Rayleigh quotients. -/
theorem rayleighQuotient_eigenvectorBasis {n : ℕ} (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) (i : Fin n) :
    LinearMap.rayleighQuotient T (hT.eigenvectorBasis hn i) =
      hT.eigenvalues hn i := by
  unfold LinearMap.rayleighQuotient
  rw [hT.apply_eigenvectorBasis hn i]
  simp [inner_smul_left, OrthonormalBasis.norm_eq_one]

/--
The largest eigenvalue is the supremum of the Rayleigh quotient over the nonzero ambient vectors.
-/
theorem eigenvalues_zero_eq_iSup_rayleighQuotient {n : ℕ} [Nontrivial E]
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n + 1) :
    hT.eigenvalues hn 0 =
      ⨆ x : { x : E // x ≠ 0 }, LinearMap.rayleighQuotient T x := by
  apply le_antisymm
  · calc
      hT.eigenvalues hn 0 =
          LinearMap.rayleighQuotient T (hT.eigenvectorBasis hn 0) := by
        rw [hT.rayleighQuotient_eigenvectorBasis hn 0]
      _ ≤ ⨆ x : { x : E // x ≠ 0 }, LinearMap.rayleighQuotient T x := by
        have hx : hT.eigenvectorBasis hn 0 ≠ 0 := by
          simpa using (hT.eigenvectorBasis hn).toBasis.ne_zero 0
        exact le_ciSup (bddAbove_range_rayleighQuotient T)
          ⟨hT.eigenvectorBasis hn 0, hx⟩
  · have hsup :
        Module.End.HasEigenvalue T
          (⨆ x : { x : E // x ≠ 0 }, LinearMap.rayleighQuotient T x : ℝ) := by
      simpa [LinearMap.rayleighQuotient] using hT.hasEigenvalue_iSup_of_finiteDimensional
    obtain ⟨i, hi⟩ := hT.exists_eigenvalues_eq hn hsup
    rw [← RCLike.ofReal_injective hi]
    exact hT.eigenvalues_antitone hn (Fin.zero_le i)

/--
The smallest eigenvalue is the infimum of the Rayleigh quotient over the nonzero ambient vectors.
-/
theorem eigenvalues_last_eq_iInf_rayleighQuotient {n : ℕ} [Nontrivial E]
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n + 1) :
    hT.eigenvalues hn (Fin.last n) =
      ⨅ x : { x : E // x ≠ 0 }, LinearMap.rayleighQuotient T x := by
  have hle_left :
      hT.eigenvalues hn (Fin.last n) ≤
        ⨅ x : { x : E // x ≠ 0 }, LinearMap.rayleighQuotient T x := by
    have hinf :
        Module.End.HasEigenvalue T
          (⨅ x : { x : E // x ≠ 0 }, LinearMap.rayleighQuotient T x : ℝ) := by
      simpa [LinearMap.rayleighQuotient] using hT.hasEigenvalue_iInf_of_finiteDimensional
    obtain ⟨i, hi⟩ := hT.exists_eigenvalues_eq hn hinf
    have hiℝ :
        hT.eigenvalues hn i =
          (⨅ x : { x : E // x ≠ 0 }, LinearMap.rayleighQuotient T x) :=
      RCLike.ofReal_injective hi
    exact (hT.eigenvalues_antitone hn (Fin.le_last i)).trans_eq hiℝ
  have hle_right :
      (⨅ x : { x : E // x ≠ 0 }, LinearMap.rayleighQuotient T x) ≤
        hT.eigenvalues hn (Fin.last n) := by
    calc
      (⨅ x : { x : E // x ≠ 0 }, LinearMap.rayleighQuotient T x) ≤
          LinearMap.rayleighQuotient T (hT.eigenvectorBasis hn (Fin.last n)) := by
        have hx : hT.eigenvectorBasis hn (Fin.last n) ≠ 0 := by
          simpa using (hT.eigenvectorBasis hn).toBasis.ne_zero (Fin.last n)
        exact ciInf_le (bddBelow_range_rayleighQuotient T)
          ⟨hT.eigenvectorBasis hn (Fin.last n), hx⟩
      _ = hT.eigenvalues hn (Fin.last n) := by
        rw [hT.rayleighQuotient_eigenvectorBasis hn (Fin.last n)]
  exact le_antisymm hle_left hle_right

/-- The largest eigenvalue is the Rayleigh min–max value over full-dimensional subspaces. -/
theorem eigenvalues_zero_eq_courantFischerMinMax_finrank {n : ℕ} [Nontrivial E]
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n + 1) :
    hT.eigenvalues hn 0 = LinearMap.courantFischerMinMax T (n + 1) := by
  calc
    hT.eigenvalues hn 0 =
        ⨆ x : { x : E // x ≠ 0 }, LinearMap.rayleighQuotient T x :=
      hT.eigenvalues_zero_eq_iSup_rayleighQuotient hn
    _ = LinearMap.courantFischerMinMax T (finrank 𝕜 E) := by
      rw [LinearMap.courantFischerMinMax_finrank]
    _ = LinearMap.courantFischerMinMax T (n + 1) := by
      rw [hn]

/-- The smallest eigenvalue is the Rayleigh max–min value over full-dimensional subspaces. -/
theorem eigenvalues_last_eq_courantFischerMaxMin_finrank {n : ℕ} [Nontrivial E]
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n + 1) :
    hT.eigenvalues hn (Fin.last n) = LinearMap.courantFischerMaxMin T (n + 1) := by
  calc
    hT.eigenvalues hn (Fin.last n) =
        ⨅ x : { x : E // x ≠ 0 }, LinearMap.rayleighQuotient T x :=
      hT.eigenvalues_last_eq_iInf_rayleighQuotient hn
    _ = LinearMap.courantFischerMaxMin T (finrank 𝕜 E) := by
      rw [LinearMap.courantFischerMaxMin_finrank]
    _ = LinearMap.courantFischerMaxMin T (n + 1) := by
      rw [hn]

/-- The largest eigenvalue is the Rayleigh max–min value over lines. -/
theorem eigenvalues_zero_eq_courantFischerMaxMin_one {n : ℕ} [Nontrivial E]
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n + 1) :
    hT.eigenvalues hn 0 = LinearMap.courantFischerMaxMin T 1 := by
  calc
    hT.eigenvalues hn 0 =
        ⨆ x : { x : E // x ≠ 0 }, LinearMap.rayleighQuotient T x :=
      hT.eigenvalues_zero_eq_iSup_rayleighQuotient hn
    _ = LinearMap.courantFischerMaxMin T 1 := by
      rw [LinearMap.courantFischerMaxMin_one]

/-- The smallest eigenvalue is the Rayleigh min–max value over lines. -/
theorem eigenvalues_last_eq_courantFischerMinMax_one {n : ℕ} [Nontrivial E]
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n + 1) :
    hT.eigenvalues hn (Fin.last n) = LinearMap.courantFischerMinMax T 1 := by
  calc
    hT.eigenvalues hn (Fin.last n) =
        ⨅ x : { x : E // x ≠ 0 }, LinearMap.rayleighQuotient T x :=
      hT.eigenvalues_last_eq_iInf_rayleighQuotient hn
    _ = LinearMap.courantFischerMinMax T 1 := by
      rw [LinearMap.courantFischerMinMax_one]

/-- Rank-one spectral decomposition for a self-adjoint operator. -/
theorem apply_eq_sum_eigenvalue_rankOne {n : ℕ} (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) (x : E) :
    T x =
      ∑ i : Fin n,
        (((hT.eigenvalues hn i : ℝ) : 𝕜) •
          InnerProductSpace.rankOne 𝕜
            (hT.eigenvectorBasis hn i) (hT.eigenvectorBasis hn i)) x := by
  calc
    T x =
        T (∑ i : Fin n, (hT.eigenvectorBasis hn).repr x i •
          hT.eigenvectorBasis hn i) := by
      rw [(hT.eigenvectorBasis hn).sum_repr x]
    _ = ∑ i : Fin n, (hT.eigenvectorBasis hn).repr x i •
          T (hT.eigenvectorBasis hn i) := by
      simp [map_sum, map_smul]
    _ = ∑ i : Fin n, (hT.eigenvectorBasis hn).repr x i •
          (((hT.eigenvalues hn i : ℝ) : 𝕜) • hT.eigenvectorBasis hn i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hT.apply_eigenvectorBasis hn i]
    _ = ∑ i : Fin n,
        (((hT.eigenvalues hn i : ℝ) : 𝕜) •
          InnerProductSpace.rankOne 𝕜
            (hT.eigenvectorBasis hn i) (hT.eigenvectorBasis hn i)) x := by
      simp only [OrthonormalBasis.repr_apply_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change
        inner 𝕜 (hT.eigenvectorBasis hn i) x •
            (((hT.eigenvalues hn i : ℝ) : 𝕜) • hT.eigenvectorBasis hn i) =
          ((hT.eigenvalues hn i : ℝ) : 𝕜) •
            (inner 𝕜 (hT.eigenvectorBasis hn i) x • hT.eigenvectorBasis hn i)
      rw [smul_smul, smul_smul]
      exact congrArg (fun c : 𝕜 ↦ c • hT.eigenvectorBasis hn i) (mul_comm _ _)

end IsSymmetric

/--
Every nonzero vector in the leading spectral subspace of the Gram operator `T†T` through
index `i` has singular quotient at least the singular value at `i`.
-/
theorem singularValues_le_singularQuotient_of_mem_gram_leadingEigenSubspace
    [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) {n : ℕ} (hn : finrank 𝕜 E = n) (i : Fin n)
    {x : E}
    (hx : x ∈ T.isSymmetric_adjoint_comp_self.leadingEigenSubspace hn (Nat.succ_le_of_lt i.2))
    (hx0 : x ≠ 0) :
    T.singularValues i ≤ singularQuotient T x := by
  have hsq : T.singularValues i ^ 2 ≤ singularQuotient T x ^ 2 := by
    calc
      T.singularValues i ^ 2 =
          T.isSymmetric_adjoint_comp_self.eigenvalues hn i := by
        rw [T.sq_singularValues_fin hn i]
      _ ≤ rayleighQuotient (LinearMap.adjoint T ∘ₗ T) x :=
        T.isSymmetric_adjoint_comp_self.eigenvalues_le_rayleighQuotient_of_mem_leadingEigenSubspace
          hn i hx hx0
      _ = singularQuotient T x ^ 2 := by
        rw [← sq_singularQuotient_eq_rayleighQuotient_adjoint_comp_self T x]
  exact le_of_sq_le_sq hsq (by unfold singularQuotient; positivity)

/--
Every nonzero vector in the trailing spectral subspace of the Gram operator `T†T` starting
at index `i` has singular quotient at most the singular value at `i`.
-/
theorem singularQuotient_le_singularValues_of_mem_gram_trailingEigenSubspace
    [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) {n : ℕ} (hn : finrank 𝕜 E = n) (i : Fin n)
    {x : E} (hx : x ∈ T.isSymmetric_adjoint_comp_self.trailingEigenSubspace hn i)
    (hx0 : x ≠ 0) :
    singularQuotient T x ≤ T.singularValues i := by
  have hsq : singularQuotient T x ^ 2 ≤ T.singularValues i ^ 2 := by
    calc
      singularQuotient T x ^ 2 =
          rayleighQuotient (LinearMap.adjoint T ∘ₗ T) x := by
        rw [sq_singularQuotient_eq_rayleighQuotient_adjoint_comp_self T x]
      _ ≤ T.isSymmetric_adjoint_comp_self.eigenvalues hn i :=
        T.isSymmetric_adjoint_comp_self.rayleighQuotient_le_eigenvalues_of_mem_trailingEigenSubspace
          hn i hx hx0
      _ = T.singularValues i ^ 2 := by
        rw [T.sq_singularValues_fin hn i]
  exact le_of_sq_le_sq hsq (T.singularValues_nonneg i)

/--
The singular value at zero-based index `i` is the supremum of the singular-quotient infima over
`(i + 1)`-dimensional subspaces of the domain.
-/
theorem singularValues_eq_singularCourantFischerMaxMin_succ
    [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) {n : ℕ} (hn : finrank 𝕜 E = n) (i : Fin n) :
    T.singularValues i = singularCourantFischerMaxMin T (i.1 + 1) := by
  let L : Submodule 𝕜 E :=
    T.isSymmetric_adjoint_comp_self.leadingEigenSubspace hn (Nat.succ_le_of_lt i.2)
  have hLdim : finrank 𝕜 L = i.1 + 1 := by
    simpa [L] using
      T.isSymmetric_adjoint_comp_self.finrank_leadingEigenSubspace hn (Nat.succ_le_of_lt i.2)
  have hLmem : T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn i ∈ L := by
    let ii : Fin (i.1 + 1) := ⟨i.1, Nat.lt_succ_self i.1⟩
    have hcast : Fin.castLE (Nat.succ_le_of_lt i.2) ii = i := by
      ext
      simp [ii]
    simpa [L, hcast] using
      T.isSymmetric_adjoint_comp_self.eigenvectorBasis_mem_leadingEigenSubspace hn
        (Nat.succ_le_of_lt i.2) ii
  have hb0 : T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn i ≠ 0 := by
    simpa using (T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn).toBasis.ne_zero i
  have hSubspace : Nonempty { x : L // (x : E) ≠ 0 } :=
    ⟨⟨⟨T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn i, hLmem⟩, hb0⟩⟩
  have hSubspaces : Nonempty { U : Submodule 𝕜 E // finrank 𝕜 U = i.1 + 1 } :=
    ⟨⟨L, hLdim⟩⟩
  have hbd :
      BddAbove (Set.range fun U : { U : Submodule 𝕜 E // finrank 𝕜 U = i.1 + 1 } =>
        minSingularQuotientOn T (U : Submodule 𝕜 E)) := by
    refine ⟨‖T.toContinuousLinearMap‖, ?_⟩
    rintro _ ⟨U, rfl⟩
    have hUpos : 0 < finrank 𝕜 (U : Submodule 𝕜 E) := by
      rw [U.property]
      omega
    obtain ⟨x, hxU, hx0⟩ := (Submodule.ne_bot_iff (U : Submodule 𝕜 E)).mp
      (Submodule.one_le_finrank_iff.mp hUpos)
    calc
      minSingularQuotientOn T (U : Submodule 𝕜 E) ≤ singularQuotient T (x : E) :=
        minSingularQuotientOn_le_of_mem T hxU hx0
      _ ≤ ‖T.toContinuousLinearMap‖ := by
        unfold singularQuotient
        exact (div_le_iff₀ (norm_pos_iff.mpr hx0)).mpr
          (T.toContinuousLinearMap.le_opNorm (x : E))
  apply le_antisymm
  · calc
      T.singularValues i ≤ minSingularQuotientOn T L := by
        unfold minSingularQuotientOn
        exact (@le_ciInf _ _ _ hSubspace) fun x =>
          singularValues_le_singularQuotient_of_mem_gram_leadingEigenSubspace T hn i
            x.val.property x.property
      _ ≤ singularCourantFischerMaxMin T (i.1 + 1) := by
        unfold singularCourantFischerMaxMin
        exact le_ciSup hbd ⟨L, hLdim⟩
  · unfold singularCourantFischerMaxMin
    refine (@ciSup_le _ _ _ hSubspaces) fun U => ?_
    obtain ⟨x, hxU, hxTrailing, hx0⟩ :=
      T.isSymmetric_adjoint_comp_self.exists_ne_zero_mem_inf_trailingEigenSubspace_of_finrank_eq_succ
        hn i U U.property
    exact (minSingularQuotientOn_le_of_mem T hxU hx0).trans
      (singularQuotient_le_singularValues_of_mem_gram_trailingEigenSubspace T hn i hxTrailing hx0)

/--
The singular value at zero-based index `i` is the infimum of the singular-quotient suprema over
`(n - i)`-dimensional subspaces of the domain, where `n` is the domain dimension.
-/
theorem singularValues_eq_singularCourantFischerMinMax_sub
    [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) {n : ℕ} (hn : finrank 𝕜 E = n) (i : Fin n) :
    T.singularValues i = singularCourantFischerMinMax T (n - i.1) := by
  let R : Submodule 𝕜 E := T.isSymmetric_adjoint_comp_self.trailingEigenSubspace hn i
  have hRdim : finrank 𝕜 R = n - i.1 := by
    simpa [R] using T.isSymmetric_adjoint_comp_self.finrank_trailingEigenSubspace hn i
  have hpos : 0 < n - i.1 := Nat.sub_pos_of_lt i.2
  have hRmem : T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn i ∈ R := by
    let j0 : Fin (n - i.1) := ⟨0, hpos⟩
    have hcast :
        (Fin.natAdd_castLEEmb (Nat.sub_le n i.1) j0 : Fin n) = i := by
      ext
      simp [Fin.natAdd_castLEEmb, j0]
      omega
    simpa [R, hcast] using
      T.isSymmetric_adjoint_comp_self.eigenvectorBasis_mem_trailingEigenSubspace hn i j0
  have hb0 : T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn i ≠ 0 := by
    simpa using (T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn).toBasis.ne_zero i
  have hSubspace : Nonempty { x : R // (x : E) ≠ 0 } :=
    ⟨⟨⟨T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn i, hRmem⟩, hb0⟩⟩
  have hSubspaces : Nonempty { U : Submodule 𝕜 E // finrank 𝕜 U = n - i.1 } :=
    ⟨⟨R, hRdim⟩⟩
  have hbd :
      BddBelow (Set.range fun U : { U : Submodule 𝕜 E // finrank 𝕜 U = n - i.1 } =>
        maxSingularQuotientOn T (U : Submodule 𝕜 E)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨U, rfl⟩
    have hUpos : 0 < finrank 𝕜 (U : Submodule 𝕜 E) := by
      rw [U.property]
      exact hpos
    obtain ⟨x, hxU, hx0⟩ := (Submodule.ne_bot_iff (U : Submodule 𝕜 E)).mp
      (Submodule.one_le_finrank_iff.mp hUpos)
    exact (by unfold singularQuotient; positivity : 0 ≤ singularQuotient T (x : E)).trans
      (le_maxSingularQuotientOn_of_mem T hxU hx0)
  apply le_antisymm
  · unfold singularCourantFischerMinMax
    refine (@le_ciInf _ _ _ hSubspaces) fun U => ?_
    obtain ⟨x, hxU, hxLeading, hx0⟩ :=
      T.isSymmetric_adjoint_comp_self.exists_ne_zero_mem_inf_leadingEigenSubspace_of_finrank_eq_sub
        hn i U U.property
    exact (singularValues_le_singularQuotient_of_mem_gram_leadingEigenSubspace T hn i
      hxLeading hx0).trans (le_maxSingularQuotientOn_of_mem T hxU hx0)
  · unfold singularCourantFischerMinMax
    calc
      (⨅ U : { U : Submodule 𝕜 E // finrank 𝕜 U = n - i.1 },
          maxSingularQuotientOn T (U : Submodule 𝕜 E)) ≤ maxSingularQuotientOn T R := by
        exact ciInf_le hbd ⟨R, hRdim⟩
      _ ≤ T.singularValues i := by
        unfold maxSingularQuotientOn
        exact (@ciSup_le _ _ _ hSubspace) fun x =>
          singularQuotient_le_singularValues_of_mem_gram_trailingEigenSubspace T hn i
            x.val.property x.property

end LinearMap

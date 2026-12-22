/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.Morse.Attachment.ManifoldHandle.Gluing
import ReasLib.Geometry.DifferentialGeometry.Topology.Morse.Attachment.ManifoldHandle.Collar
import ReasLib.Geometry.DifferentialGeometry.Topology.Morse.Attachment.ManifoldHandle.ModifiedFunction
import ReasLib.Geometry.DifferentialGeometry.Topology.Morse.Attachment.ManifoldHandle.Isotopy
import ReasLib.Geometry.DifferentialGeometry.Topology.Morse.RegularLevel.NoCriticalValues
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # The smooth manifold obtained by handle attachment

Use the rounded sublevel to chart the handle adjunction and prove smoothness of the cell
and lower inclusions. The resulting diffeomorphism is accompanied by control of the
sublevel isotopy on the deep part of the manifold. -/

namespace DifferentialGeometry.Topology.Morse

open DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Analysis.ODE
open scoped _root_.Topology _root_.Manifold ContDiff

noncomputable section

namespace ManifoldCellAttachment

open CellAttachment

@[reducible]
noncomputable def morseRoundedSublevelChartedSpace {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ R₀ R₁ R₁' : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hδr : δ < r ^ 2) (hR : R₀ < R₁) (hR0 : 0 ≤ R₀)
    (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hR₁₂ : R₁ < R₁') (hR₁₂R : R₁' ≤ data.R) (hR₁₂R' : R₁' ≤ data.smoothRadius)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hreg_f : ∀ x : M, f x = c - ε → ¬ IsCriticalPointAt I f x) :
    ChartedSpace (MorseHalfSpace m)
      (SublevelSpace (morseRoundedFunction hk c ε r δ R₀ R₁ data) c) :=
  manifoldSublevelChartedSpace I (morseRoundedFunction hk c ε r δ R₀ R₁ data) c
    (contMDiff_morseRoundedFunction hk c ε r δ R₀ R₁ R₁' data hf hR hR0 hR₁₂ hR₁₂R hR₁₂R')
    (fun _x hx => morseRoundedFunction_no_critical_at_level hk c ε r δ R₀ R₁ R₁' data hε hδ hδr hR hR0
      hbig hR₁₂ hR₁₂R hR₁₂R' hreg_f hx)

theorem morseRoundedSublevelIsManifold {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ R₀ R₁ R₁' : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hδr : δ < r ^ 2) (hR : R₀ < R₁) (hR0 : 0 ≤ R₀)
    (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hR₁₂ : R₁ < R₁') (hR₁₂R : R₁' ≤ data.R) (hR₁₂R' : R₁' ≤ data.smoothRadius)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hreg_f : ∀ x : M, f x = c - ε → ¬ IsCriticalPointAt I f x) :
    @IsManifold ℝ _ (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (SublevelSpace (morseRoundedFunction hk c ε r δ R₀ R₁ data) c) _
      (morseRoundedSublevelChartedSpace hk c ε r δ R₀ R₁ R₁' data hε hδ hδr hR hR0 hbig
        hR₁₂ hR₁₂R hR₁₂R' hf hreg_f) := by
  let _ : ChartedSpace (MorseHalfSpace m)
      (SublevelSpace (morseRoundedFunction hk c ε r δ R₀ R₁ data) c) :=
    morseRoundedSublevelChartedSpace hk c ε r δ R₀ R₁ R₁' data hε hδ hδr hR hR0 hbig
      hR₁₂ hR₁₂R hR₁₂R' hf hreg_f
  exact manifoldSublevelIsManifold I (morseRoundedFunction hk c ε r δ R₀ R₁ data) c
    (contMDiff_morseRoundedFunction hk c ε r δ R₀ R₁ R₁' data hf hR hR0 hR₁₂ hR₁₂R hR₁₂R')
    (fun x hx => morseRoundedFunction_no_critical_at_level hk c ε r δ R₀ R₁ R₁' data hε hδ hδr hR hR0
      hbig hR₁₂ hR₁₂R hR₁₂R' hreg_f hx)

theorem handleRoundEmbedding_mem_roundedSublevel {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ R₀' R₁' : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hR : R₀' < R₁') (hR0' : 0 ≤ R₀') (hbig' : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀' ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    (hR₁big : 2 * (data.R / 2) ^ 2 - 2 * ε ≤ R₁' ^ 2) (hR₁₂R : R₁' ≤ data.R)
    (d : StandardHandle k (m + 1 - k)) :
    morseRoundedFunction hk c ε r δ R₀' R₁' data
        (handleRoundEmbedding hk c ε r δ θ data d) ≤ c := by
  have hm : (handleRoundEmbedding hk c ε r δ θ data d ∈ morseRoundedAttachment hk c ε r δ data) =
      (handleRoundEmbedding hk c ε r δ θ data d ∈
        {y : M | morseRoundedFunction hk c ε r δ R₀' R₁' data y ≤ c}) :=
    congrArg (fun s : Set M => handleRoundEmbedding hk c ε r δ θ data d ∈ s)
      (sublevel_morseRoundedFunction_eq_roundedAttachment hk c ε r δ R₀' R₁' data hε hδ hR hR0'
        hbig' hRbig hR₁big hR₁₂R).symm
  simpa using Eq.mp hm (handleRoundEmbedding_mem_rounded hk c ε r δ θ data hε hδ hθ hδr hεr' d)

theorem contMDiff_handleRoundEmbedding_sublevel {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ R₀' R₁' R₁'' : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [T2Space M] [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H}
    [I.Boundaryless] [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hr : 0 < r) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hR : R₀' < R₁') (hR0' : 0 ≤ R₀') (hbig' : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀' ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    (hR₁big : 2 * (data.R / 2) ^ 2 - 2 * ε ≤ R₁' ^ 2) (hR₁₂R : R₁' ≤ data.R)
    (hR₁₂ : R₁' < R₁'') (hR₁₂R'' : R₁'' ≤ data.R) (hR₁₂R''' : R₁'' ≤ data.smoothRadius)
    (hRR' : data.R < data.smoothRadius)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hreg_f : ∀ x : M, f x = c - ε → ¬ IsCriticalPointAt I f x)
    [NeZero k] [NeZero (m + 1 - k)]
    [Fact (k = (k - 1) + 1)] [Fact (m + 1 - k = (m + 1 - k - 1) + 1)] :
    @ContMDiff ℝ _
      (EuclideanSpace ℝ (Fin ((k - 1) + 1)) × EuclideanSpace ℝ (Fin (((m + 1 - k - 1) + 1)))) _ _
      (ModelProd (EuclideanHalfSpace ((k - 1) + 1)) (EuclideanHalfSpace ((m + 1 - k - 1) + 1))) _
      ((modelWithCornersEuclideanHalfSpace ((k - 1) + 1)).prod
        (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1)))
      (StandardHandle k (m + 1 - k)) _ (standardHandleChartedSpace k (m + 1 - k))
      (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m)
      (SublevelSpace (morseRoundedFunction hk c ε r δ R₀' R₁' data) c) _
      (morseRoundedSublevelChartedSpace hk c ε r δ R₀' R₁' R₁'' data hε hδ hδr hR hR0' hbig'
        hR₁₂ hR₁₂R'' hR₁₂R''' hf hreg_f)
      (⊤ : ℕ∞)
      (fun d : StandardHandle k (m + 1 - k) =>
        (⟨handleRoundEmbedding hk c ε r δ θ data d,
          handleRoundEmbedding_mem_roundedSublevel hk c ε r δ θ R₀' R₁' data hε hδ hθ hδr hεr'
            hR hR0' hbig' hRbig hR₁big hR₁₂R d⟩ :
          SublevelSpace (morseRoundedFunction hk c ε r δ R₀' R₁' data) c)) := by
  let _ : ChartedSpace (ModelProd (EuclideanHalfSpace ((k - 1) + 1))
      (EuclideanHalfSpace ((m + 1 - k - 1) + 1))) (StandardHandle k (m + 1 - k)) :=
    standardHandleChartedSpace k (m + 1 - k)
  exact contMDiff_sublevelCorestrict (I := I)
    (morseRoundedFunction hk c ε r δ R₀' R₁' data) c
    (contMDiff_morseRoundedFunction hk c ε r δ R₀' R₁' R₁'' data hf hR hR0' hR₁₂ hR₁₂R'' hR₁₂R''')
    (fun x hx => morseRoundedFunction_no_critical_at_level hk c ε r δ R₀' R₁' R₁'' data hε hδ hδr hR
      hR0' hbig' hR₁₂ hR₁₂R'' hR₁₂R''' hreg_f hx)
    (handleRoundEmbedding hk c ε r δ θ data)
    (contMDiff_handleRoundEmbedding hk c ε r δ θ data hε hδ hθ hδr hθr hr hεr hRR')
    (fun d => handleRoundEmbedding_mem_roundedSublevel hk c ε r δ θ R₀' R₁' data hε hδ hθ hδr hεr'
      hR hR0' hbig' hRbig hR₁big hR₁₂R d)
    (hcs := morseRoundedSublevelChartedSpace hk c ε r δ R₀' R₁' R₁'' data hε hδ hδr hR hR0' hbig'
      hR₁₂ hR₁₂R'' hR₁₂R''' hf hreg_f)
    (hchart := by intro y; rfl)

theorem contMDiff_handleRoundEmbedding_sublevel_zero {m : ℕ}
    (c ε r δ θ R₀' R₁' R₁'' : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [T2Space M] [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H}
    [I.Boundaryless] [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (data : MorseChart (m + 1) 0 (Nat.zero_le (m + 1)) c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hr : 0 < r) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hR : R₀' < R₁') (hR0' : 0 ≤ R₀') (hbig' : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀' ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    (hR₁big : 2 * (data.R / 2) ^ 2 - 2 * ε ≤ R₁' ^ 2) (hR₁₂R : R₁' ≤ data.R)
    (hR₁₂ : R₁' < R₁'') (hR₁₂R'' : R₁'' ≤ data.R) (hR₁₂R''' : R₁'' ≤ data.smoothRadius)
    (hRR' : data.R < data.smoothRadius)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hreg_f : ∀ x : M, f x = c - ε → ¬ IsCriticalPointAt I f x)
    [NeZero (m + 1)] :
    @ContMDiff ℝ _
      (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin (((m + 1 - 1) + 1)))) _ _
      (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace ((m + 1 - 1) + 1))) _
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 0))).prod (modelWithCornersEuclideanHalfSpace ((m + 1 - 1) + 1)))
      (StandardHandle 0 (m + 1)) _ (standardHandleZeroChartedSpace (m + 1))
      (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m)
      (SublevelSpace (morseRoundedFunction (Nat.zero_le (m + 1)) c ε r δ R₀' R₁' data) c) _
      (morseRoundedSublevelChartedSpace (Nat.zero_le (m + 1)) c ε r δ R₀' R₁' R₁'' data hε hδ hδr hR
        hR0' hbig' hR₁₂ hR₁₂R'' hR₁₂R''' hf hreg_f)
      (⊤ : ℕ∞)
      (fun d : StandardHandle 0 (m + 1) =>
        (⟨handleRoundEmbedding (Nat.zero_le (m + 1)) c ε r δ θ data d,
          handleRoundEmbedding_mem_roundedSublevel (Nat.zero_le (m + 1)) c ε r δ θ R₀' R₁' data hε hδ hθ
            hδr hεr' hR hR0' hbig' hRbig hR₁big hR₁₂R d⟩ :
          SublevelSpace (morseRoundedFunction (Nat.zero_le (m + 1)) c ε r δ R₀' R₁' data) c)) := by
  let _ : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 0))
      (EuclideanHalfSpace ((m + 1 - 1) + 1))) (StandardHandle 0 (m + 1)) :=
    standardHandleZeroChartedSpace (m + 1)
  exact contMDiff_sublevelCorestrict (I := I)
    (morseRoundedFunction (Nat.zero_le (m + 1)) c ε r δ R₀' R₁' data) c
    (contMDiff_morseRoundedFunction (Nat.zero_le (m + 1)) c ε r δ R₀' R₁' R₁'' data hf hR hR0' hR₁₂
      hR₁₂R'' hR₁₂R''')
    (fun x hx => morseRoundedFunction_no_critical_at_level (Nat.zero_le (m + 1)) c ε r δ R₀' R₁' R₁'' data
      hε hδ hδr hR hR0' hbig' hR₁₂ hR₁₂R'' hR₁₂R''' hreg_f hx)
    (handleRoundEmbedding (Nat.zero_le (m + 1)) c ε r δ θ data)
    (contMDiff_handleRoundEmbedding_zero c ε r δ θ data hε hδ hθ hδr hθr hr hεr hRR')
    (fun d => handleRoundEmbedding_mem_roundedSublevel (Nat.zero_le (m + 1)) c ε r δ θ R₀' R₁' data hε hδ
      hθ hδr hεr' hR hR0' hbig' hRbig hR₁big hR₁₂R d)
    (hcs := morseRoundedSublevelChartedSpace (Nat.zero_le (m + 1)) c ε r δ R₀' R₁' R₁'' data hε hδ hδr hR
      hR0' hbig' hR₁₂ hR₁₂R'' hR₁₂R''' hf hreg_f)
    (hchart := by intro y; rfl)

theorem contMDiff_handleRoundEmbedding_sublevel_top {m : ℕ}
    (c ε r δ θ R₀' R₁' R₁'' : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [T2Space M] [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H}
    [I.Boundaryless] [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (data : MorseChart (m + 1) (m + 1) (le_rfl : m + 1 ≤ m + 1) c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hr : 0 < r) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hR : R₀' < R₁') (hR0' : 0 ≤ R₀') (hbig' : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀' ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    (hR₁big : 2 * (data.R / 2) ^ 2 - 2 * ε ≤ R₁' ^ 2) (hR₁₂R : R₁' ≤ data.R)
    (hR₁₂ : R₁' < R₁'') (hR₁₂R'' : R₁'' ≤ data.R) (hR₁₂R''' : R₁'' ≤ data.smoothRadius)
    (hRR' : data.R < data.smoothRadius)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hreg_f : ∀ x : M, f x = c - ε → ¬ IsCriticalPointAt I f x)
    [NeZero (m + 1)] :
    @ContMDiff ℝ _
      (EuclideanSpace ℝ (Fin (((m + 1 - 1) + 1))) × EuclideanSpace ℝ (Fin 0)) _ _
      (ModelProd (EuclideanHalfSpace (((m + 1 - 1) + 1))) (EuclideanSpace ℝ (Fin 0))) _
      ((modelWithCornersEuclideanHalfSpace (((m + 1 - 1) + 1))).prod (𝓘(ℝ, EuclideanSpace ℝ (Fin 0))))
      (StandardHandle (m + 1) (m + 1 - (m + 1))) _ (standardHandleTopSubChartedSpace (m + 1))
      (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m)
      (SublevelSpace (morseRoundedFunction (le_rfl : m + 1 ≤ m + 1) c ε r δ R₀' R₁' data) c) _
      (morseRoundedSublevelChartedSpace (le_rfl : m + 1 ≤ m + 1) c ε r δ R₀' R₁' R₁'' data hε hδ hδr
        hR hR0' hbig' hR₁₂ hR₁₂R'' hR₁₂R''' hf hreg_f)
      (⊤ : ℕ∞)
      (fun d : StandardHandle (m + 1) (m + 1 - (m + 1)) =>
        (⟨handleRoundEmbedding (le_rfl : m + 1 ≤ m + 1) c ε r δ θ data d,
          handleRoundEmbedding_mem_roundedSublevel (le_rfl : m + 1 ≤ m + 1) c ε r δ θ R₀' R₁' data
            hε hδ hθ hδr hεr' hR hR0' hbig' hRbig hR₁big hR₁₂R d⟩ :
          SublevelSpace (morseRoundedFunction (le_rfl : m + 1 ≤ m + 1) c ε r δ R₀' R₁' data) c)) := by
  let _ : ChartedSpace (ModelProd (EuclideanHalfSpace (((m + 1 - 1) + 1)))
      (EuclideanSpace ℝ (Fin 0))) (StandardHandle (m + 1) (m + 1 - (m + 1))) :=
    standardHandleTopSubChartedSpace (m + 1)
  exact contMDiff_sublevelCorestrict (I := I)
    (morseRoundedFunction (le_rfl : m + 1 ≤ m + 1) c ε r δ R₀' R₁' data) c
    (contMDiff_morseRoundedFunction (le_rfl : m + 1 ≤ m + 1) c ε r δ R₀' R₁' R₁'' data hf hR hR0'
      hR₁₂ hR₁₂R'' hR₁₂R''')
    (fun x hx => morseRoundedFunction_no_critical_at_level (le_rfl : m + 1 ≤ m + 1) c ε r δ R₀' R₁'
      R₁'' data hε hδ hδr hR hR0' hbig' hR₁₂ hR₁₂R'' hR₁₂R''' hreg_f hx)
    (handleRoundEmbedding (le_rfl : m + 1 ≤ m + 1) c ε r δ θ data)
    (contMDiff_handleRoundEmbedding_top c ε r δ θ data hε hδ hθ hδr hθr hr hεr hRR')
    (fun d => handleRoundEmbedding_mem_roundedSublevel (le_rfl : m + 1 ≤ m + 1) c ε r δ θ R₀' R₁'
      data hε hδ hθ hδr hεr' hR hR0' hbig' hRbig hR₁big hR₁₂R d)
    (hcs := morseRoundedSublevelChartedSpace (le_rfl : m + 1 ≤ m + 1) c ε r δ R₀' R₁' R₁'' data hε hδ
      hδr hR hR0' hbig' hR₁₂ hR₁₂R'' hR₁₂R''' hf hreg_f)
    (hchart := by intro y; rfl)

private noncomputable def homeomorphOfSetEq {M : Type*} [TopologicalSpace M] {s t : Set M}
    (h : s = t) : {x : M // x ∈ s} ≃ₜ {x : M // x ∈ t} where
  toEquiv := Set.equivOfEq h
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val (by
    intro x
    rw [← h]
    exact x.2)
  continuous_invFun := Continuous.subtype_mk continuous_subtype_val (by
    intro x
    rw [h]
    exact x.2)

private noncomputable def morseHandleAdjunctionEquivRoundedSublevelSharp {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ R₀ R₁ : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hδr : δ < r ^ 2) (hr : 0 < r)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hbigR : r ^ 2 + ε + δ ≤ data.R ^ 2 / 8)
    (hR : R₀ < R₁) (hR0 : 0 ≤ R₀) (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    (hR₁big : 2 * (data.R / 2) ^ 2 - 2 * ε ≤ R₁ ^ 2)
    (hR₁₂R : R₁ ≤ data.R)
    (hcont : Continuous f) :
    Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε
        (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R))) ≃ₜ
      SublevelSpace (morseRoundedFunction hk c ε r δ R₀ R₁ data) c :=
  (morseHandleAdjunctionEquivRounded hk c ε r δ data hε hδ hδr hr hεr' hbigR hcont).trans
    (homeomorphOfSetEq (by
      exact (sublevel_morseRoundedFunction_eq_roundedAttachment hk c ε r δ R₀ R₁ data
        hε hδ hR hR0 hbig hRbig hR₁big hR₁₂R).symm))

/-! ## Charts on the adjunction space -/

noncomputable def morseHandleAdjunctionEquivRoundedSublevel {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ R₀ R₀' R₁' : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hR0 : 0 ≤ R₀) (hR0lt : R₀ < data.R) (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    (hR : R₀' < R₁') (hR0' : 0 ≤ R₀') (hbig' : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀' ^ 2)
    (hR₁big : 2 * (data.R / 2) ^ 2 - 2 * ε ≤ R₁' ^ 2) (hR₁₂R : R₁' ≤ data.R)
    (hcont : Continuous f) :
    Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε
        (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R))) ≃ₜ
      SublevelSpace (morseRoundedFunction hk c ε r δ R₀' R₁' data) c :=
  ((morseHandleRoundAdjunctionHomeoCapRounded hk c ε r δ θ R₀ data hε hδ hθ hδr hθr hr hεr hεr'
      hR0 hR0lt hbig hRbig hcont).trans
    (subtypeSetHomeomorph (morseCapRoundedLowerUnion_eq_roundedAttachment hk c ε r δ θ data
      hε hδ hθ hδr hθr hr hεr' hRbig))).trans
    (subtypeSetHomeomorph (sublevel_morseRoundedFunction_eq_roundedAttachment hk c ε r δ R₀' R₁' data
      hε hδ hR hR0' hbig' hRbig hR₁big hR₁₂R).symm)

@[reducible]
noncomputable def morseHandleAdjunctionChartedSpace {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ R₀ R₀' R₁' R₁'' : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hr : 0 < r)
    (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hR0 : 0 ≤ R₀) (hR0lt : R₀ < data.R) (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    (hR : R₀' < R₁') (hR0' : 0 ≤ R₀') (hbig' : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀' ^ 2)
    (hR₁big : 2 * (data.R / 2) ^ 2 - 2 * ε ≤ R₁' ^ 2) (hR₁₂R : R₁' ≤ data.R)
    (hR₁₂ : R₁' < R₁'') (hR₁₂R'' : R₁'' ≤ data.R) (hR₁₂R''' : R₁'' ≤ data.smoothRadius)
    (hcont : Continuous f)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hreg_f : ∀ x : M, f x = c - ε → ¬ IsCriticalPointAt I f x)
    :
    ChartedSpace (MorseHalfSpace m)
      (Handle.AdjunctionSpace k (m + 1 - k)
        (morseAttachingEmbedding hk c ε r data hε
          (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R)))) := by
  let _ : ChartedSpace (MorseHalfSpace m)
      (SublevelSpace (morseRoundedFunction hk c ε r δ R₀' R₁' data) c) :=
    morseRoundedSublevelChartedSpace hk c ε r δ R₀' R₁' R₁'' data hε hδ hδr hR hR0' hbig' hR₁₂
      hR₁₂R'' hR₁₂R''' hf hreg_f
  exact chartedSpaceOfHomeomorph
    (morseHandleAdjunctionEquivRoundedSublevel hk c ε r δ θ R₀ R₀' R₁' data hε hδ hθ hδr
      hθr hr hεr hεr' hR0 hR0lt hbig hRbig hR hR0' hbig' hR₁big hR₁₂R hcont)

theorem morseHandleAdjunctionEquivRoundedSublevel_lower {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ R₀ R₀' R₁' : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hR0 : 0 ≤ R₀) (hR0lt : R₀ < data.R) (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    (hR : R₀' < R₁') (hR0' : 0 ≤ R₀') (hbig' : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀' ^ 2)
    (hR₁big : 2 * (data.R / 2) ^ 2 - 2 * ε ≤ R₁' ^ 2) (hR₁₂R : R₁' ≤ data.R)
    (hcont : Continuous f)
    (x : SublevelSpace f (c - ε)) :
    (morseHandleAdjunctionEquivRoundedSublevel hk c ε r δ θ R₀ R₀' R₁' data hε hδ hθ
      hδr hθr hr hεr hεr' hR0 hR0lt hbig hRbig hR hR0' hbig' hR₁big hR₁₂R hcont
      (Handle.lower (morseAttachingEmbedding hk c ε r data hε hεr) x)).1 =
      morseCapRoundedLowerRound hk c ε r δ θ data x.1 := by
  dsimp [morseHandleAdjunctionEquivRoundedSublevel]
  exact morseHandleRoundAdjunctionHomeoCapRounded_lower hk c ε r δ θ R₀ data hε hδ hθ hδr hθr hr hεr
    hεr' hR0 hR0lt hbig hRbig hcont x

theorem morseHandleAdjunctionEquivRoundedSublevel_cell {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ R₀ R₀' R₁' : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hR0 : 0 ≤ R₀) (hR0lt : R₀ < data.R) (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    (hR : R₀' < R₁') (hR0' : 0 ≤ R₀') (hbig' : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀' ^ 2)
    (hR₁big : 2 * (data.R / 2) ^ 2 - 2 * ε ≤ R₁' ^ 2) (hR₁₂R : R₁' ≤ data.R)
    (hcont : Continuous f)
    (d : StandardHandle k (m + 1 - k)) :
    (morseHandleAdjunctionEquivRoundedSublevel hk c ε r δ θ R₀ R₀' R₁' data hε hδ hθ
      hδr hθr hr hεr hεr' hR0 hR0lt hbig hRbig hR hR0' hbig' hR₁big hR₁₂R hcont
      (Handle.cell (morseAttachingEmbedding hk c ε r data hε hεr) d)).1 =
      handleRoundEmbedding hk c ε r δ θ data d := by
  dsimp [morseHandleAdjunctionEquivRoundedSublevel]
  exact morseHandleRoundAdjunctionHomeoCapRounded_cell hk c ε r δ θ R₀ data hε hδ hθ hδr hθr hr hεr
    hεr' hR0 hR0lt hbig hRbig hcont d

private theorem morseCapRoundedLowerRound_eq_self_of_deep {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ η : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hδ : 0 < δ) (hθ : 0 < θ) (hη : r ^ 2 + δ ≤ 2 * η)
    {x : M} (hx : f x ≤ c - ε - η) :
    morseCapRoundedLowerRound hk c ε r δ θ data x = x := by
  by_cases hb : x ∈ morseChartBallImage hk c data
  · rcases hb with ⟨y, hy, hxy⟩
    have hsrc : y ∈ data.χ.source := data.closedBall_subset_source y (le_of_lt hy)
    have hsymm : data.χ.symm x = y := by
      rw [← hxy]
      exact data.χ.left_inv hsrc
    have hneg : r ^ 2 + 2 * ε + δ ≤ ‖negPart hk y‖ ^ 2 := by
      have hnorm := data.normalForm_on y (le_of_lt hy)
      have hsplit := morseNormalForm_split hk c y
      have hfx : f (data.χ y) ≤ c - ε - η := by
        simpa [← hxy] using hx
      have hnonneg : 0 ≤ ‖posPart hk y‖ ^ 2 := sq_nonneg _
      nlinarith only [hη, hnorm, hsplit, hfx, hnonneg]
    dsimp [morseCapRoundedLowerRound]
    rw [ite_eq_left ⟨y, hy, hxy⟩]
    have hself : modelLowerRoundMap hk ε r δ θ (data.χ.symm x) = data.χ.symm x := by
      rw [hsymm]
      exact modelLowerRoundMap_eq_self_of_ge hk ε r δ θ hθ hδ y hneg
    rw [hself]
    rw [hsymm]
    exact hxy
  · dsimp [morseCapRoundedLowerRound]
    rw [ite_eq_right hb]

theorem morseHandleAdjunctionEquivRoundedSublevel_lower_deep {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ R₀ R₀' R₁' η : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hR0 : 0 ≤ R₀) (hR0lt : R₀ < data.R) (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    (hR : R₀' < R₁') (hR0' : 0 ≤ R₀') (hbig' : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀' ^ 2)
    (hR₁big : 2 * (data.R / 2) ^ 2 - 2 * ε ≤ R₁' ^ 2) (hR₁₂R : R₁' ≤ data.R)
    (hcont : Continuous f) (hη : r ^ 2 + δ ≤ 2 * η)
    {x : M} (hx : f x ≤ c - ε) (hdeep : f x ≤ c - ε - η) :
    (morseHandleAdjunctionEquivRoundedSublevel hk c ε r δ θ R₀ R₀' R₁' data hε hδ hθ hδr
      hθr hr hεr hεr' hR0 hR0lt hbig hRbig hR hR0' hbig' hR₁big hR₁₂R hcont
      (Handle.lower (morseAttachingEmbedding hk c ε r data hε hεr) ⟨x, hx⟩)).1 = x := by
  rw [morseHandleAdjunctionEquivRoundedSublevel_lower hk c ε r δ θ R₀ R₀' R₁' data hε hδ hθ hδr
    hθr hr hεr hεr' hR0 hR0lt hbig hRbig hR hR0' hbig' hR₁big hR₁₂R hcont ⟨x, hx⟩]
  exact morseCapRoundedLowerRound_eq_self_of_deep hk c ε r δ θ η data hδ hθ hη hdeep

theorem morseHandleAdjunctionEquivRoundedSublevel_symm_rel_deep {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ R₀ R₀' R₁' η : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hr : 0 < r) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hR0 : 0 ≤ R₀) (hR0lt : R₀ < data.R) (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    (hR : R₀' < R₁') (hR0' : 0 ≤ R₀') (hbig' : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀' ^ 2)
    (hR₁big : 2 * (data.R / 2) ^ 2 - 2 * ε ≤ R₁' ^ 2) (hR₁₂R : R₁' ≤ data.R)
    (hcont : Continuous f) (hη : r ^ 2 + δ ≤ 2 * η)
    {y : M} (hy : f y ≤ c - ε - η)
    (hy_round : morseRoundedFunction hk c ε r δ R₀' R₁' data y ≤ c) :
    (morseHandleAdjunctionEquivRoundedSublevel hk c ε r δ θ R₀ R₀' R₁' data hε hδ hθ hδr
      hθr hr hεr hεr' hR0 hR0lt hbig hRbig hR hR0' hbig' hR₁big hR₁₂R hcont).symm ⟨y, hy_round⟩ =
      Handle.lower (morseAttachingEmbedding hk c ε r data hε
        (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R)))
        ⟨y, by
          have hsum : 0 ≤ r ^ 2 + δ := by positivity
          have hη0 : 0 ≤ η := by nlinarith only [hη, hsum]
          change f y ≤ c - ε
          nlinarith only [hy, hη0]⟩ := by
  have hto : (morseHandleAdjunctionEquivRoundedSublevel hk c ε r δ θ R₀ R₀' R₁' data hε hδ hθ hδr
      hθr hr hεr hεr' hR0 hR0lt hbig hRbig hR hR0' hbig' hR₁big hR₁₂R hcont)
      (Handle.lower (morseAttachingEmbedding hk c ε r data hε
        (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R)))
        ⟨y, by
          have hsum : 0 ≤ r ^ 2 + δ := by positivity
          have hη0 : 0 ≤ η := by nlinarith only [hη, hsum]
          change f y ≤ c - ε
          nlinarith only [hy, hη0]⟩) = ⟨y, hy_round⟩ := by
    apply Subtype.ext
    rw [morseHandleAdjunctionEquivRoundedSublevel_lower hk c ε r δ θ R₀ R₀' R₁' data hε hδ hθ hδr
      hθr hr hεr hεr' hR0 hR0lt hbig hRbig hR hR0' hbig' hR₁big hR₁₂R hcont ⟨y, by
        have hsum : 0 ≤ r ^ 2 + δ := by positivity
        have hη0 : 0 ≤ η := by nlinarith only [hη, hsum]
        change f y ≤ c - ε
        nlinarith only [hy, hη0]⟩]
    exact morseCapRoundedLowerRound_eq_self_of_deep hk c ε r δ θ η data hδ hθ hη hy
  exact (congrArg (fun z => (morseHandleAdjunctionEquivRoundedSublevel hk c ε r δ θ R₀ R₀' R₁' data
      hε hδ hθ hδr hθr hr hεr hεr' hR0 hR0lt hbig hRbig hR hR0' hbig' hR₁big hR₁₂R hcont).symm z)
      hto.symm).trans
    ((morseHandleAdjunctionEquivRoundedSublevel hk c ε r δ θ R₀ R₀' R₁' data hε hδ hθ hδr hθr hr
      hεr hεr' hR0 hR0lt hbig hRbig hR hR0' hbig' hR₁big hR₁₂R hcont).left_inv
      (Handle.lower (morseAttachingEmbedding hk c ε r data hε
        (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R)))
        ⟨y, by
          have hsum : 0 ≤ r ^ 2 + δ := by positivity
          have hη0 : 0 ≤ η := by nlinarith only [hη, hsum]
          change f y ≤ c - ε
          nlinarith only [hy, hη0]⟩))

theorem contMDiff_morseHandleAdjunctionCell {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ R₀ R₀' R₁' R₁'' : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hr : 0 < r) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hR0 : 0 ≤ R₀) (hR0lt : R₀ < data.R) (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    (hR : R₀' < R₁') (hR0' : 0 ≤ R₀') (hbig' : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀' ^ 2)
    (hR₁big : 2 * (data.R / 2) ^ 2 - 2 * ε ≤ R₁' ^ 2) (hR₁₂R : R₁' ≤ data.R)
    (hR₁₂ : R₁' < R₁'') (hR₁₂R'' : R₁'' ≤ data.R) (hR₁₂R''' : R₁'' ≤ data.smoothRadius)
    (hRR' : data.R < data.smoothRadius) (hcont : Continuous f)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hreg_f : ∀ x : M, f x = c - ε → ¬ IsCriticalPointAt I f x)
    [NeZero k] [NeZero (m + 1 - k)] :
    @ContMDiff ℝ _
      (EuclideanSpace ℝ (Fin ((k - 1) + 1)) × EuclideanSpace ℝ (Fin (((m + 1 - k - 1) + 1)))) _ _
      (ModelProd (EuclideanHalfSpace ((k - 1) + 1)) (EuclideanHalfSpace ((m + 1 - k - 1) + 1))) _
      ((modelWithCornersEuclideanHalfSpace ((k - 1) + 1)).prod
        (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1)))
      (StandardHandle k (m + 1 - k)) _ (standardHandleChartedSpace k (m + 1 - k))
      (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m)
      (Handle.AdjunctionSpace k (m + 1 - k)
        (morseAttachingEmbedding hk c ε r data hε
          (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R)))) _
      (morseHandleAdjunctionChartedSpace hk c ε r δ θ R₀ R₀' R₁' R₁'' data hε hδ hθ hδr hθr hr
        hεr hεr' hR0 hR0lt hbig hRbig hR hR0' hbig' hR₁big hR₁₂R hR₁₂ hR₁₂R'' hR₁₂R''' hcont hf hreg_f)
      (⊤ : ℕ∞)
      (Handle.cell (morseAttachingEmbedding hk c ε r data hε
        (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R)))) := by
  classical
  let φ : AttachingRegion k (m + 1 - k) → SublevelSpace f (c - ε) :=
    morseAttachingEmbedding hk c ε r data hε
      (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R))
  let H : Handle.AdjunctionSpace k (m + 1 - k) φ ≃ₜ
      SublevelSpace (morseRoundedFunction hk c ε r δ R₀' R₁' data) c :=
    morseHandleAdjunctionEquivRoundedSublevel hk c ε r δ θ R₀ R₀' R₁' data hε hδ hθ hδr
      hθr hr hεr hεr' hR0 hR0lt hbig hRbig hR hR0' hbig' hR₁big hR₁₂R hcont
  let _ : ChartedSpace (MorseHalfSpace m)
      (SublevelSpace (morseRoundedFunction hk c ε r δ R₀' R₁' data) c) :=
    morseRoundedSublevelChartedSpace hk c ε r δ R₀' R₁' R₁'' data hε hδ hδr hR hR0' hbig' hR₁₂
      hR₁₂R'' hR₁₂R''' hf hreg_f
  let _ : IsManifold (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (SublevelSpace (morseRoundedFunction hk c ε r δ R₀' R₁' data) c) :=
    morseRoundedSublevelIsManifold hk c ε r δ R₀' R₁' R₁'' data hε hδ hδr hR hR0' hbig' hR₁₂
      hR₁₂R'' hR₁₂R''' hf hreg_f
  let _ : ChartedSpace (ModelProd (EuclideanHalfSpace ((k - 1) + 1))
      (EuclideanHalfSpace ((m + 1 - k - 1) + 1))) (StandardHandle k (m + 1 - k)) :=
    standardHandleChartedSpace k (m + 1 - k)
  have hf_lower : @ContMDiff ℝ _
      (EuclideanSpace ℝ (Fin ((k - 1) + 1)) × EuclideanSpace ℝ (Fin (((m + 1 - k - 1) + 1)))) _ _
      (ModelProd (EuclideanHalfSpace ((k - 1) + 1)) (EuclideanHalfSpace ((m + 1 - k - 1) + 1))) _
      ((modelWithCornersEuclideanHalfSpace ((k - 1) + 1)).prod
        (modelWithCornersEuclideanHalfSpace ((m + 1 - k - 1) + 1)))
      (StandardHandle k (m + 1 - k)) _ (standardHandleChartedSpace k (m + 1 - k))
      (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m)
      (SublevelSpace (morseRoundedFunction hk c ε r δ R₀' R₁' data) c) _
      (morseRoundedSublevelChartedSpace hk c ε r δ R₀' R₁' R₁'' data hε hδ hδr hR hR0' hbig' hR₁₂
        hR₁₂R'' hR₁₂R''' hf hreg_f)
      (⊤ : ℕ∞)
      (fun d : StandardHandle k (m + 1 - k) => H.toFun (Handle.cell φ d)) := by
    refine (contMDiff_handleRoundEmbedding_sublevel hk c ε r δ θ R₀' R₁' R₁'' data hε hδ hθ hδr hθr hr
      hεr hεr' hR hR0' hbig' hRbig hR₁big hR₁₂R hR₁₂ hR₁₂R'' hR₁₂R''' hRR' hf hreg_f).congr ?_
    intro d
    apply Subtype.ext
    exact morseHandleAdjunctionEquivRoundedSublevel_cell hk c ε r δ θ R₀ R₀' R₁' data hε hδ
      hθ hδr hθr hr hεr hεr' hR0 hR0lt hbig hRbig hR hR0' hbig' hR₁big hR₁₂R hcont d
  exact Handle.contMDiff_cell_of_contMDiff (I := morseModelWithCornersHalfSpace m) (φ := φ)
    (h := H) (hf := hf_lower)

theorem contMDiff_morseHandleAdjunctionCell_zero {m : ℕ}
    (c ε r δ θ R₀ R₀' R₁' R₁'' : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (data : MorseChart (m + 1) 0 (Nat.zero_le (m + 1)) c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hr : 0 < r) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hR0 : 0 ≤ R₀) (hR0lt : R₀ < data.R) (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    (hR : R₀' < R₁') (hR0' : 0 ≤ R₀') (hbig' : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀' ^ 2)
    (hR₁big : 2 * (data.R / 2) ^ 2 - 2 * ε ≤ R₁' ^ 2) (hR₁₂R : R₁' ≤ data.R)
    (hR₁₂ : R₁' < R₁'') (hR₁₂R'' : R₁'' ≤ data.R) (hR₁₂R''' : R₁'' ≤ data.smoothRadius)
    (hRR' : data.R < data.smoothRadius) (hcont : Continuous f)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hreg_f : ∀ x : M, f x = c - ε → ¬ IsCriticalPointAt I f x)
    [NeZero (m + 1)] :
    @ContMDiff ℝ _
      (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin (((m + 1 - 1) + 1)))) _ _
      (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace ((m + 1 - 1) + 1))) _
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 0))).prod (modelWithCornersEuclideanHalfSpace ((m + 1 - 1) + 1)))
      (StandardHandle 0 (m + 1)) _ (standardHandleZeroChartedSpace (m + 1))
      (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m)
      (Handle.AdjunctionSpace 0 (m + 1)
        (morseAttachingEmbedding (Nat.zero_le (m + 1)) c ε r data hε
          (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R)))) _
      (morseHandleAdjunctionChartedSpace (Nat.zero_le (m + 1)) c ε r δ θ R₀ R₀' R₁' R₁'' data
        hε hδ hθ hδr hθr hr hεr hεr' hR0 hR0lt hbig hRbig hR hR0' hbig' hR₁big hR₁₂R hR₁₂ hR₁₂R''
        hR₁₂R''' hcont hf hreg_f)
      (⊤ : ℕ∞)
      (Handle.cell (morseAttachingEmbedding (Nat.zero_le (m + 1)) c ε r data hε
        (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R)))) := by
  classical
  let φ : AttachingRegion 0 (m + 1) → SublevelSpace f (c - ε) :=
    morseAttachingEmbedding (Nat.zero_le (m + 1)) c ε r data hε
      (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R))
  let H : Handle.AdjunctionSpace 0 (m + 1) φ ≃ₜ
      SublevelSpace (morseRoundedFunction (Nat.zero_le (m + 1)) c ε r δ R₀' R₁' data) c :=
    morseHandleAdjunctionEquivRoundedSublevel (Nat.zero_le (m + 1)) c ε r δ θ R₀ R₀' R₁' data
      hε hδ hθ hδr hθr hr hεr hεr' hR0 hR0lt hbig hRbig hR hR0' hbig' hR₁big hR₁₂R hcont
  let _ : ChartedSpace (MorseHalfSpace m)
      (SublevelSpace (morseRoundedFunction (Nat.zero_le (m + 1)) c ε r δ R₀' R₁' data) c) :=
    morseRoundedSublevelChartedSpace (Nat.zero_le (m + 1)) c ε r δ R₀' R₁' R₁'' data hε hδ hδr hR hR0'
      hbig' hR₁₂ hR₁₂R'' hR₁₂R''' hf hreg_f
  let _ : IsManifold (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (SublevelSpace (morseRoundedFunction (Nat.zero_le (m + 1)) c ε r δ R₀' R₁' data) c) :=
    morseRoundedSublevelIsManifold (Nat.zero_le (m + 1)) c ε r δ R₀' R₁' R₁'' data hε hδ hδr hR hR0'
      hbig' hR₁₂ hR₁₂R'' hR₁₂R''' hf hreg_f
  let _ : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 0))
      (EuclideanHalfSpace ((m + 1 - 1) + 1))) (StandardHandle 0 (m + 1)) :=
    standardHandleZeroChartedSpace (m + 1)
  have hf_lower : @ContMDiff ℝ _
      (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin (((m + 1 - 1) + 1)))) _ _
      (ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace ((m + 1 - 1) + 1))) _
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin 0))).prod (modelWithCornersEuclideanHalfSpace ((m + 1 - 1) + 1)))
      (StandardHandle 0 (m + 1)) _ (standardHandleZeroChartedSpace (m + 1))
      (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m)
      (SublevelSpace (morseRoundedFunction (Nat.zero_le (m + 1)) c ε r δ R₀' R₁' data) c) _
      (morseRoundedSublevelChartedSpace (Nat.zero_le (m + 1)) c ε r δ R₀' R₁' R₁'' data hε hδ hδr hR hR0'
        hbig' hR₁₂ hR₁₂R'' hR₁₂R''' hf hreg_f)
      (⊤ : ℕ∞)
      (fun d : StandardHandle 0 (m + 1) => H.toFun (Handle.cell φ d)) := by
    refine (contMDiff_handleRoundEmbedding_sublevel_zero c ε r δ θ R₀' R₁' R₁'' data hε hδ hθ hδr hθr
      hr hεr hεr' hR hR0' hbig' hRbig hR₁big hR₁₂R hR₁₂ hR₁₂R'' hR₁₂R''' hRR' hf hreg_f).congr ?_
    intro d
    apply Subtype.ext
    exact morseHandleAdjunctionEquivRoundedSublevel_cell (Nat.zero_le (m + 1)) c ε r δ θ R₀ R₀'
      R₁' data hε hδ hθ hδr hθr hr hεr hεr' hR0 hR0lt hbig hRbig hR hR0' hbig' hR₁big hR₁₂R hcont d
  let _ : ChartedSpace (MorseHalfSpace m) (Handle.AdjunctionSpace 0 (m + 1) φ) :=
    adjunctionChartedSpace φ H
  let _ : IsManifold (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞) (Handle.AdjunctionSpace 0 (m + 1) φ) :=
    adjunctionIsManifold (morseModelWithCornersHalfSpace m) φ H
  have hsymm : ContMDiff (morseModelWithCornersHalfSpace m) (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      H.symm :=
    contMDiff_adjunctionHomeomorph_symm (morseModelWithCornersHalfSpace m) φ H
  have hcomp : ContMDiff ((𝓘(ℝ, EuclideanSpace ℝ (Fin 0))).prod
        (modelWithCornersEuclideanHalfSpace ((m + 1 - 1) + 1)))
      (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (fun d : StandardHandle 0 (m + 1) => H.symm.toFun (H.toFun (Handle.cell φ d))) :=
    hsymm.comp hf_lower
  refine hcomp.congr ?_
  intro d
  exact (H.left_inv (Handle.cell φ d)).symm

theorem contMDiff_morseHandleAdjunctionCell_top {m : ℕ}
    (c ε r δ θ R₀ R₀' R₁' R₁'' : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (data : MorseChart (m + 1) (m + 1) (le_rfl : m + 1 ≤ m + 1) c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hr : 0 < r) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hR0 : 0 ≤ R₀) (hR0lt : R₀ < data.R) (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    (hR : R₀' < R₁') (hR0' : 0 ≤ R₀') (hbig' : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀' ^ 2)
    (hR₁big : 2 * (data.R / 2) ^ 2 - 2 * ε ≤ R₁' ^ 2) (hR₁₂R : R₁' ≤ data.R)
    (hR₁₂ : R₁' < R₁'') (hR₁₂R'' : R₁'' ≤ data.R) (hR₁₂R''' : R₁'' ≤ data.smoothRadius)
    (hRR' : data.R < data.smoothRadius) (hcont : Continuous f)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hreg_f : ∀ x : M, f x = c - ε → ¬ IsCriticalPointAt I f x)
    [NeZero (m + 1)] :
    @ContMDiff ℝ _
      (EuclideanSpace ℝ (Fin (((m + 1 - 1) + 1))) × EuclideanSpace ℝ (Fin 0)) _ _
      (ModelProd (EuclideanHalfSpace (((m + 1 - 1) + 1))) (EuclideanSpace ℝ (Fin 0))) _
      ((modelWithCornersEuclideanHalfSpace (((m + 1 - 1) + 1))).prod (𝓘(ℝ, EuclideanSpace ℝ (Fin 0))))
      (StandardHandle (m + 1) (m + 1 - (m + 1))) _ (standardHandleTopSubChartedSpace (m + 1))
      (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m)
      (Handle.AdjunctionSpace (m + 1) (m + 1 - (m + 1))
        (morseAttachingEmbedding (le_rfl : m + 1 ≤ m + 1) c ε r data hε
          (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R)))) _
      (morseHandleAdjunctionChartedSpace (le_rfl : m + 1 ≤ m + 1) c ε r δ θ R₀ R₀' R₁' R₁''
        data hε hδ hθ hδr hθr hr hεr hεr' hR0 hR0lt hbig hRbig hR hR0' hbig' hR₁big hR₁₂R hR₁₂
        hR₁₂R'' hR₁₂R''' hcont hf hreg_f)
      (⊤ : ℕ∞)
      (Handle.cell (morseAttachingEmbedding (le_rfl : m + 1 ≤ m + 1) c ε r data hε
        (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R)))) := by
  classical
  let φ : AttachingRegion (m + 1) (m + 1 - (m + 1)) → SublevelSpace f (c - ε) :=
    morseAttachingEmbedding (le_rfl : m + 1 ≤ m + 1) c ε r data hε
      (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R))
  let H : Handle.AdjunctionSpace (m + 1) (m + 1 - (m + 1)) φ ≃ₜ
      SublevelSpace (morseRoundedFunction (le_rfl : m + 1 ≤ m + 1) c ε r δ R₀' R₁' data) c :=
    morseHandleAdjunctionEquivRoundedSublevel (le_rfl : m + 1 ≤ m + 1) c ε r δ θ R₀ R₀' R₁'
      data hε hδ hθ hδr hθr hr hεr hεr' hR0 hR0lt hbig hRbig hR hR0' hbig' hR₁big hR₁₂R hcont
  let _ : ChartedSpace (MorseHalfSpace m)
      (SublevelSpace (morseRoundedFunction (le_rfl : m + 1 ≤ m + 1) c ε r δ R₀' R₁' data) c) :=
    morseRoundedSublevelChartedSpace (le_rfl : m + 1 ≤ m + 1) c ε r δ R₀' R₁' R₁'' data hε hδ hδr hR
      hR0' hbig' hR₁₂ hR₁₂R'' hR₁₂R''' hf hreg_f
  let _ : IsManifold (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (SublevelSpace (morseRoundedFunction (le_rfl : m + 1 ≤ m + 1) c ε r δ R₀' R₁' data) c) :=
    morseRoundedSublevelIsManifold (le_rfl : m + 1 ≤ m + 1) c ε r δ R₀' R₁' R₁'' data hε hδ hδr hR
      hR0' hbig' hR₁₂ hR₁₂R'' hR₁₂R''' hf hreg_f
  let _ : ChartedSpace (ModelProd (EuclideanHalfSpace (((m + 1 - 1) + 1)))
      (EuclideanSpace ℝ (Fin 0))) (StandardHandle (m + 1) (m + 1 - (m + 1))) :=
    standardHandleTopSubChartedSpace (m + 1)
  have hf_lower : @ContMDiff ℝ _
      (EuclideanSpace ℝ (Fin (((m + 1 - 1) + 1))) × EuclideanSpace ℝ (Fin 0)) _ _
      (ModelProd (EuclideanHalfSpace (((m + 1 - 1) + 1))) (EuclideanSpace ℝ (Fin 0))) _
      ((modelWithCornersEuclideanHalfSpace (((m + 1 - 1) + 1))).prod (𝓘(ℝ, EuclideanSpace ℝ (Fin 0))))
      (StandardHandle (m + 1) (m + 1 - (m + 1))) _ (standardHandleTopSubChartedSpace (m + 1))
      (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m)
      (SublevelSpace (morseRoundedFunction (le_rfl : m + 1 ≤ m + 1) c ε r δ R₀' R₁' data) c) _
      (morseRoundedSublevelChartedSpace (le_rfl : m + 1 ≤ m + 1) c ε r δ R₀' R₁' R₁'' data hε hδ hδr
        hR hR0' hbig' hR₁₂ hR₁₂R'' hR₁₂R''' hf hreg_f)
      (⊤ : ℕ∞)
      (fun d : StandardHandle (m + 1) (m + 1 - (m + 1)) => H.toFun (Handle.cell φ d)) := by
    refine (contMDiff_handleRoundEmbedding_sublevel_top c ε r δ θ R₀' R₁' R₁'' data hε hδ hθ hδr hθr
      hr hεr hεr' hR hR0' hbig' hRbig hR₁big hR₁₂R hR₁₂ hR₁₂R'' hR₁₂R''' hRR' hf hreg_f).congr ?_
    intro d
    apply Subtype.ext
    exact morseHandleAdjunctionEquivRoundedSublevel_cell (le_rfl : m + 1 ≤ m + 1) c ε r δ θ R₀
      R₀' R₁' data hε hδ hθ hδr hθr hr hεr hεr' hR0 hR0lt hbig hRbig hR hR0' hbig' hR₁big hR₁₂R hcont d
  let _ : ChartedSpace (MorseHalfSpace m) (Handle.AdjunctionSpace (m + 1) (m + 1 - (m + 1)) φ) :=
    adjunctionChartedSpace φ H
  let _ : IsManifold (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (Handle.AdjunctionSpace (m + 1) (m + 1 - (m + 1)) φ) :=
    adjunctionIsManifold (morseModelWithCornersHalfSpace m) φ H
  have hsymm : ContMDiff (morseModelWithCornersHalfSpace m) (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      H.symm :=
    contMDiff_adjunctionHomeomorph_symm (morseModelWithCornersHalfSpace m) φ H
  have hcomp : ContMDiff ((modelWithCornersEuclideanHalfSpace (((m + 1 - 1) + 1))).prod
        (𝓘(ℝ, EuclideanSpace ℝ (Fin 0))))
      (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (fun d : StandardHandle (m + 1) (m + 1 - (m + 1)) => H.symm.toFun (H.toFun (Handle.cell φ d))) :=
    hsymm.comp hf_lower
  refine hcomp.congr ?_
  intro d
  exact (H.left_inv (Handle.cell φ d)).symm

theorem contMDiff_morseHandleAdjunctionLower {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ η R₀ R₁ R₀' R₁' R₁'' : ℝ) {H : Type} [TopologicalSpace H] {M : Type}
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hr : 0 < r) (hη : 0 < η) (hηθ : 2 * η ≤ r ^ 2 - θ) (hηε : η < ε)
    (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hR0 : 0 ≤ R₀) (hR0lt : R₀ < data.R) (hR0lt1 : R₀ < R₁)
    (hR1R : R₁ ≤ data.R) (hR1R' : R₁ ≤ data.smoothRadius) (h2R0lt1 : 2 * R₀ < R₁)
    (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    (hR0ltf : R₀ < R₁') (hR : R₀' < R₁') (hR0' : 0 ≤ R₀')
    (hbig' : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀' ^ 2)
    (hR₁big : 2 * (data.R / 2) ^ 2 - 2 * ε ≤ R₁' ^ 2)
    (hR₁₂R : R₁' ≤ data.R) (hR₁₂R' : R₁' < data.R)
    (hR₁₂ : R₁' < R₁'') (hR₁₂R'' : R₁'' ≤ data.R) (hR₁₂R''' : R₁'' ≤ data.smoothRadius)
    (hcont : Continuous f)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hreg_f : ∀ x : M, f x = c - ε → ¬ IsCriticalPointAt I f x)
    :
    @ContMDiff ℝ _ (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m)
      (SublevelSpace f (c - ε)) _ (manifoldSublevelChartedSpace I f (c - ε) hf hreg_f)
      (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m)
      (Handle.AdjunctionSpace k (m + 1 - k)
        (morseAttachingEmbedding hk c ε r data hε
          (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R)))) _
      (morseHandleAdjunctionChartedSpace hk c ε r δ θ R₀ R₀' R₁' R₁'' data hε hδ hθ hδr
        hθr hr hεr hεr' hR0 hR0lt hbig hRbig hR hR0' hbig' hR₁big hR₁₂R hR₁₂ hR₁₂R'' hR₁₂R''' hcont
        hf hreg_f)
      (⊤ : ℕ∞)
      (Handle.lower (morseAttachingEmbedding hk c ε r data hε
        (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R)))) := by
  classical
  let φ : AttachingRegion k (m + 1 - k) → SublevelSpace f (c - ε) :=
    morseAttachingEmbedding hk c ε r data hε
      (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R))
  let H : Handle.AdjunctionSpace k (m + 1 - k) φ ≃ₜ
      SublevelSpace (morseRoundedFunction hk c ε r δ R₀' R₁' data) c :=
    morseHandleAdjunctionEquivRoundedSublevel hk c ε r δ θ R₀ R₀' R₁' data hε hδ hθ hδr
      hθr hr hεr hεr' hR0 hR0lt hbig hRbig hR hR0' hbig' hR₁big hR₁₂R hcont
  let _ : ChartedSpace (MorseHalfSpace m) (SublevelSpace f (c - ε)) :=
    manifoldSublevelChartedSpace I f (c - ε) hf hreg_f
  let _ : ChartedSpace (MorseHalfSpace m)
      (SublevelSpace (morseRoundedFunction hk c ε r δ R₀' R₁' data) c) :=
    morseRoundedSublevelChartedSpace hk c ε r δ R₀' R₁' R₁'' data hε hδ hδr hR hR0' hbig' hR₁₂
      hR₁₂R'' hR₁₂R''' hf hreg_f
  let _ : IsManifold (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞) (SublevelSpace f (c - ε)) :=
    manifoldSublevelIsManifold I f (c - ε) hf hreg_f
  let _ : IsManifold (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (SublevelSpace (morseRoundedFunction hk c ε r δ R₀' R₁' data) c) :=
    morseRoundedSublevelIsManifold hk c ε r δ R₀' R₁' R₁'' data hε hδ hδr hR hR0' hbig' hR₁₂
      hR₁₂R'' hR₁₂R''' hf hreg_f
  have hlower : ∀ x : SublevelSpace f (c - ε),
      H.toFun (Handle.lower φ x) =
        (⟨morseCapRoundedLowerRoundGlobal hk c ε r δ θ η data x.1,
          morseCapRoundedLowerRoundGlobal_mem_roundedSublevel hk c ε r δ θ η R₀ R₀' R₁' data hε hδ
            hθ hδr hθr hr hη hR0 hR0lt hbig hRbig hR hR0' hbig' hR₁big hR₁₂R x.2⟩ :
          SublevelSpace (morseRoundedFunction hk c ε r δ R₀' R₁' data) c) := by
    intro x
    apply Subtype.ext
    change (H.toFun (Handle.lower φ x)).1 = morseCapRoundedLowerRoundGlobal hk c ε r δ θ η data x.1
    dsimp [H]
    rw [morseHandleAdjunctionEquivRoundedSublevel_lower hk c ε r δ θ R₀ R₀' R₁' data hε hδ
      hθ hδr hθr hr hεr hεr' hR0 hR0lt hbig hRbig hR hR0' hbig' hR₁big hR₁₂R hcont x]
    exact (morseCapRoundedLowerRoundGlobal_eq_round_of_sublevel hk c ε r δ θ η data hη x.2).symm
  have hmap : @ContMDiff ℝ _ (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m)
      (SublevelSpace f (c - ε)) _ (manifoldSublevelChartedSpace I f (c - ε) hf hreg_f)
      (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m)
      (SublevelSpace (morseRoundedFunction hk c ε r δ R₀' R₁' data) c) _
      (morseRoundedSublevelChartedSpace hk c ε r δ R₀' R₁' R₁'' data hε hδ hδr hR hR0' hbig' hR₁₂
        hR₁₂R'' hR₁₂R''' hf hreg_f)
      (⊤ : ℕ∞)
      (fun x : SublevelSpace f (c - ε) =>
        (⟨morseCapRoundedLowerRoundGlobal hk c ε r δ θ η data x.1,
          morseCapRoundedLowerRoundGlobal_mem_roundedSublevel hk c ε r δ θ η R₀ R₀' R₁' data hε hδ
            hθ hδr hθr hr hη hR0 hR0lt hbig hRbig hR hR0' hbig' hR₁big hR₁₂R x.2⟩ :
          SublevelSpace (morseRoundedFunction hk c ε r δ R₀' R₁' data) c)) := by
    exact contMDiff_manifoldSublevelMap_of_interior (I := I) f
      (morseRoundedFunction hk c ε r δ R₀' R₁' data) (c - ε) c hf
      (contMDiff_morseRoundedFunction hk c ε r δ R₀' R₁' R₁'' data hf hR hR0' hR₁₂ hR₁₂R'' hR₁₂R''')
      hreg_f
      (fun x hx => morseRoundedFunction_no_critical_at_level hk c ε r δ R₀' R₁' R₁'' data hε hδ hδr
        hR hR0' hbig' hR₁₂ hR₁₂R'' hR₁₂R''' hreg_f hx)
      (morseCapRoundedLowerRoundGlobal hk c ε r δ θ η data)
      (contMDiff_morseCapRoundedLowerRoundGlobal hk c ε r δ θ η R₀ R₁ data hε hδ hθ hδr hθr hη hηθ
        hηε hR0 hR0lt1 hR1R hR1R' h2R0lt1 hbig hcont)
      (fun y hy => morseCapRoundedLowerRoundGlobal_mem_roundedSublevel hk c ε r δ θ η R₀ R₀' R₁' data
        hε hδ hθ hδr hθr hr hη hR0 hR0lt hbig hRbig hR hR0' hbig' hR₁big hR₁₂R hy)
      (fun y hy => morseCapRoundedLowerRoundGlobal_lt_roundedSublevel hk c ε r δ θ η R₀ R₀' R₁' data
        hε hδ hθ hδr hθr hη hR0 hR0lt hbig hR hR0' hbig' hR₁₂R' hR0ltf hy)
  have hf_lower : @ContMDiff ℝ _ (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m)
      (SublevelSpace f (c - ε)) _ (manifoldSublevelChartedSpace I f (c - ε) hf hreg_f)
      (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m)
      (SublevelSpace (morseRoundedFunction hk c ε r δ R₀' R₁' data) c) _
      (morseRoundedSublevelChartedSpace hk c ε r δ R₀' R₁' R₁'' data hε hδ hδr hR hR0' hbig' hR₁₂
        hR₁₂R'' hR₁₂R''' hf hreg_f)
      (⊤ : ℕ∞)
      (fun x : SublevelSpace f (c - ε) => H.toFun (Handle.lower φ x)) := by
    refine hmap.congr ?_
    intro x
    exact hlower x
  exact Handle.contMDiff_lower_of_contMDiff (I := morseModelWithCornersHalfSpace m) (φ := φ)
    (h := H) (hf := hf_lower)

private theorem morseHandleAdjunctionEquivRoundedSublevelSharp_lower {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ R₀ R₁ η : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hδr : δ < r ^ 2) (hr : 0 < r)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hbigR : r ^ 2 + ε + δ ≤ data.R ^ 2 / 8)
    (hR : R₀ < R₁) (hR0 : 0 ≤ R₀) (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    (hR₁big : 2 * (data.R / 2) ^ 2 - 2 * ε ≤ R₁ ^ 2)
    (hR₁₂R : R₁ ≤ data.R)
    (hcont : Continuous f) (hη : r ^ 2 + δ ≤ 2 * η) {x : M} (hx : f x ≤ c - ε - η) :
    (morseHandleAdjunctionEquivRoundedSublevelSharp hk c ε r δ R₀ R₁ data hε hδ hδr hr hεr' hbigR
      hR hR0 hbig hRbig hR₁big hR₁₂R hcont
      (Handle.lower (morseAttachingEmbedding hk c ε r data hε
        (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R)))
        ⟨x, by
          have hsum : 0 ≤ r ^ 2 + δ := by positivity
          have hη0 : 0 ≤ η := by nlinarith only [hη, hsum]
          exact le_trans hx (by nlinarith only [hη0])⟩)).1 = x := by
  change morseSharpUnionRound hk c ε r δ data
    (morseHandleAdjunctionHomeoUnion hk c ε r data hε (ne_of_gt hr)
      (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R)) hcont
      (Handle.lower (morseAttachingEmbedding hk c ε r data hε
        (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R)))
        ⟨x, by
          have hsum : 0 ≤ r ^ 2 + δ := by positivity
          have hη0 : 0 ≤ η := by nlinarith only [hη, hsum]
          exact le_trans hx (by nlinarith only [hη0])⟩)).1 = x
  rw [morseHandleAdjunctionHomeoUnion_lower hk c ε r data hε (ne_of_gt hr)
    (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R)) hcont
    ⟨x, by
      have hsum : 0 ≤ r ^ 2 + δ := by positivity
      have hη0 : 0 ≤ η := by nlinarith only [hη, hsum]
      exact le_trans hx (by nlinarith only [hη0])⟩]
  exact morseSharpUnionRound_eq_self_of_deep hk c ε r δ η data hδ hη hx

theorem morseHandleAdjunctionHomeoUnion_symm_lower {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hr : r ≠ 0) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hcont : Continuous f)
    (x : SublevelSpace f (c - ε)) :
    (morseHandleAdjunctionHomeoUnion hk c ε r data hε hr hεr hcont).symm
      ⟨x.1, Or.inl x.2⟩ = Handle.lower (morseAttachingEmbedding hk c ε r data hε hεr) x := by
  have hto : (morseHandleAdjunctionHomeoUnion hk c ε r data hε hr hεr hcont)
      (Handle.lower (morseAttachingEmbedding hk c ε r data hε hεr) x) = ⟨x.1, Or.inl x.2⟩ :=
    morseHandleAdjunctionHomeoUnion_lower hk c ε r data hε hr hεr hcont x
  exact ((morseHandleAdjunctionHomeoUnion hk c ε r data hε hr hεr hcont).symm_apply_eq).mpr
    hto.symm

theorem morseHandleAdjunctionCell_injective {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hr : r ≠ 0) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hcont : Continuous f) :
    Function.Injective (Handle.cell (morseAttachingEmbedding hk c ε r data hε hεr)) := by
  intro d d' hdd'
  have hto := congrArg (morseHandleAdjunctionHomeoUnion hk c ε r data hε hr hεr hcont) hdd'
  rw [morseHandleAdjunctionHomeoUnion_cell hk c ε r data hε hr hεr hcont d] at hto
  rw [morseHandleAdjunctionHomeoUnion_cell hk c ε r data hε hr hεr hcont d'] at hto
  exact handleEmbedding_injective hk c ε r data hε hr hεr (congrArg Subtype.val hto)

noncomputable def morseHandleAdjunctionLowerRangeHomeo {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hr : r ≠ 0) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hcont : Continuous f) :
    SublevelSpace f (c - ε) ≃ₜ
      {z : Handle.AdjunctionSpace k (m + 1 - k) (morseAttachingEmbedding hk c ε r data hε hεr) //
        z ∈ Set.range (Handle.lower (morseAttachingEmbedding hk c ε r data hε hεr))} := by
  let h : Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε hεr) ≃ₜ
      {x : M // x ∈ sublevel f (c - ε) ∪ Set.range (handleEmbedding hk c ε r data)} :=
    morseHandleAdjunctionHomeoUnion hk c ε r data hε hr hεr hcont
  let toFun : SublevelSpace f (c - ε) →
      {z : Handle.AdjunctionSpace k (m + 1 - k) (morseAttachingEmbedding hk c ε r data hε hεr) //
        z ∈ Set.range (Handle.lower (morseAttachingEmbedding hk c ε r data hε hεr))} :=
    fun x => ⟨Handle.lower (morseAttachingEmbedding hk c ε r data hε hεr) x, ⟨x, rfl⟩⟩
  let invFun : {z : Handle.AdjunctionSpace k (m + 1 - k)
        (morseAttachingEmbedding hk c ε r data hε hεr) //
        z ∈ Set.range (Handle.lower (morseAttachingEmbedding hk c ε r data hε hεr))} →
      SublevelSpace f (c - ε) :=
    fun z =>
      ⟨(h z.1).1, by
        rcases z.2 with ⟨x₀, hx₀⟩
        rw [← hx₀]
        rw [morseHandleAdjunctionHomeoUnion_lower hk c ε r data hε hr hεr hcont x₀]
        exact x₀.2⟩
  let e : SublevelSpace f (c - ε) ≃
      {z : Handle.AdjunctionSpace k (m + 1 - k) (morseAttachingEmbedding hk c ε r data hε hεr) //
        z ∈ Set.range (Handle.lower (morseAttachingEmbedding hk c ε r data hε hεr))} := by
    refine { toFun := toFun, invFun := invFun, left_inv := ?_, right_inv := ?_ }
    · intro x
      apply Subtype.ext
      have hto := morseHandleAdjunctionHomeoUnion_lower hk c ε r data hε hr hεr hcont x
      dsimp [invFun, toFun]
      rw [hto]
    · intro z
      rcases z.2 with ⟨x₀, hx₀⟩
      apply Subtype.ext
      apply h.injective
      have hto := morseHandleAdjunctionHomeoUnion_lower hk c ε r data hε hr hεr hcont x₀
      have hz : h z.1 = ⟨x₀.1, Or.inl x₀.2⟩ := by
        rw [← hx₀]
        exact hto
      have hL := morseHandleAdjunctionHomeoUnion_lower hk c ε r data hε hr hεr hcont (invFun z)
      dsimp [toFun]
      rw [hL, hz]
      apply Subtype.ext
      change (h z.1).1 = x₀.1
      rw [hz]
  refine { toEquiv := e, continuous_toFun := ?_, continuous_invFun := ?_ }
  · exact Continuous.subtype_mk (continuous_lower (morseAttachingEmbedding hk c ε r data hε hεr)) (by
      intro x
      exact ⟨x, rfl⟩)
  · exact Continuous.subtype_mk
      (continuous_subtype_val.comp (h.continuous.comp continuous_subtype_val)) (by
        intro z
        rcases z.2 with ⟨x₀, hx₀⟩
        change (h z.1).1 ∈ sublevel f (c - ε)
        rw [← hx₀]
        rw [morseHandleAdjunctionHomeoUnion_lower hk c ε r data hε hr hεr hcont x₀]
        exact x₀.2)
noncomputable def morseHandleAdjunctionCellRangeHomeo {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hr : r ≠ 0) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hcont : Continuous f) :
    StandardHandle k (m + 1 - k) ≃ₜ
      {z : Handle.AdjunctionSpace k (m + 1 - k) (morseAttachingEmbedding hk c ε r data hε hεr) //
        z ∈ Set.range (Handle.cell (morseAttachingEmbedding hk c ε r data hε hεr))} := by
  let h : Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε hεr) ≃ₜ
      {x : M // x ∈ sublevel f (c - ε) ∪ Set.range (handleEmbedding hk c ε r data)} :=
    morseHandleAdjunctionHomeoUnion hk c ε r data hε hr hεr hcont
  have hT2 : T2Space (Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε hεr)) := h.symm.t2Space
  let _ := hT2
  let f : StandardHandle k (m + 1 - k) ≃
      {z : Handle.AdjunctionSpace k (m + 1 - k) (morseAttachingEmbedding hk c ε r data hε hεr) //
        z ∈ Set.range (Handle.cell (morseAttachingEmbedding hk c ε r data hε hεr))} :=
    Equiv.ofBijective (fun d =>
      ⟨Handle.cell (morseAttachingEmbedding hk c ε r data hε hεr) d, ⟨d, rfl⟩⟩)
      (by
        constructor
        · intro d d' hdd'
          apply morseHandleAdjunctionCell_injective hk c ε r data hε hr hεr hcont
          exact congrArg Subtype.val hdd'
        · intro z
          refine ⟨Classical.choose z.2, ?_⟩
          apply Subtype.ext
          exact Classical.choose_spec z.2)
  have hfcont : Continuous f := by
    dsimp [f]
    exact Continuous.subtype_mk (continuous_cell (morseAttachingEmbedding hk c ε r data hε hεr)) (by
      intro d
      exact ⟨d, rfl⟩)
  exact Continuous.homeoOfEquivCompactToT2 (f := f) hfcont

theorem isClosed_range_handleEmbedding {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R) :
    IsClosed (Set.range (handleEmbedding hk c ε r data)) := by
  have hcomp : IsCompact (Set.range (handleEmbedding hk c ε r data)) := by
    rw [← Set.image_univ]
    exact (isCompact_univ.image (handleEmbedding_continuous hk c ε r data hε hεr))
  exact hcomp.isClosed

theorem isOpen_morseHandleAdjunction_cellPart {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hr : r ≠ 0) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hcont : Continuous f) :
    IsOpen (Set.range (Handle.cell (morseAttachingEmbedding hk c ε r data hε hεr)) \
      Set.range (Handle.lower (morseAttachingEmbedding hk c ε r data hε hεr))) := by
  let h : Handle.AdjunctionSpace k (m + 1 - k) (morseAttachingEmbedding hk c ε r data hε hεr) ≃ₜ
      {x : M // x ∈ sublevel f (c - ε) ∪ Set.range (handleEmbedding hk c ε r data)} :=
    morseHandleAdjunctionHomeoUnion hk c ε r data hε hr hεr hcont
  let S : Set (Handle.AdjunctionSpace k (m + 1 - k) (morseAttachingEmbedding hk c ε r data hε hεr)) :=
    Set.range (Handle.cell (morseAttachingEmbedding hk c ε r data hε hεr)) \
      Set.range (Handle.lower (morseAttachingEmbedding hk c ε r data hε hεr))
  have hIm : h '' S = {y : {x : M // x ∈ sublevel f (c - ε) ∪
        Set.range (handleEmbedding hk c ε r data)} |
      y.1 ∈ Set.range (handleEmbedding hk c ε r data) \ sublevel f (c - ε)} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases hz.1 with ⟨d, rfl⟩
      rw [morseHandleAdjunctionHomeoUnion_cell hk c ε r data hε hr hεr hcont d]
      constructor
      · exact ⟨d, rfl⟩
      · intro hy
        apply hz.2
        have hiff := (handleEmbedding_mem_lower_iff hk c ε r data hε hεr d).mp hy
        have hreg : d ∈ attachingRegion k (m + 1 - k) := by
          simpa [attachingRegion] using hiff
        rcases (Set.mem_range.mp (by rw [range_attachingInclusion]; exact hreg)) with ⟨a, ha⟩
        refine ⟨morseAttachingEmbedding hk c ε r data hε hεr a, ?_⟩
        rw [← ha]
        exact (Handle.adjunction_coherence (morseAttachingEmbedding hk c ε r data hε hεr) a).symm
    · intro hy
      rcases hy.1 with ⟨d, hd⟩
      have hyc : y = h (Handle.cell (morseAttachingEmbedding hk c ε r data hε hεr) d) := by
        apply Subtype.ext
        rw [morseHandleAdjunctionHomeoUnion_cell hk c ε r data hε hr hεr hcont d]
        exact hd.symm
      refine ⟨h.symm y, ?_, ?_⟩
      · constructor
        · rw [hyc]
          exact ⟨d, (h.symm_apply_apply (Handle.cell (morseAttachingEmbedding hk c ε r data hε hεr) d)).symm⟩
        · intro hl
          apply hy.2
          rcases hl with ⟨x, hx⟩
          have hyx : y = h (Handle.lower (morseAttachingEmbedding hk c ε r data hε hεr) x) := by
            calc
              y = h (h.symm y) := (h.apply_symm_apply y).symm
              _ = h (Handle.lower (morseAttachingEmbedding hk c ε r data hε hεr) x) := by
                rw [hx]
          have hy1' : y.1 = x.1 := by
            rw [hyx]
            rw [morseHandleAdjunctionHomeoUnion_lower hk c ε r data hε hr hεr hcont x]
          rw [hy1']
          exact x.2
      · exact h.apply_symm_apply y
  have hOpen : IsOpen ({y : {x : M // x ∈ sublevel f (c - ε) ∪
        Set.range (handleEmbedding hk c ε r data)} |
      y.1 ∈ Set.range (handleEmbedding hk c ε r data) \ sublevel f (c - ε)}) := by
    have hclS : IsClosed (sublevel f (c - ε)) := isClosed_Iic.preimage hcont
    have hOpenM : IsOpen (Set.compl (sublevel f (c - ε))) := hclS.isOpen_compl
    have hPre : IsOpen ((Set.compl (sublevel f (c - ε))).preimage (fun y : {x : M //
        x ∈ sublevel f (c - ε) ∪ Set.range (handleEmbedding hk c ε r data)} => y.1)) :=
      hOpenM.preimage continuous_subtype_val
    have hEqSet : {y : {x : M // x ∈ sublevel f (c - ε) ∪
          Set.range (handleEmbedding hk c ε r data)} |
        y.1 ∈ Set.range (handleEmbedding hk c ε r data) \ sublevel f (c - ε)} =
        {y : {x : M // x ∈ sublevel f (c - ε) ∪
          Set.range (handleEmbedding hk c ε r data)} |
        y.1 ∉ sublevel f (c - ε)} := by
      ext y
      constructor
      · intro hy
        exact hy.2
      · intro hy
        have hyU : y.1 ∈ sublevel f (c - ε) ∪ Set.range (handleEmbedding hk c ε r data) := y.2
        rcases hyU with hsub | hrng
        · exact False.elim (hy hsub)
        · exact ⟨hrng, hy⟩
    rw [hEqSet]
    exact hPre
  have hEq : h.symm '' (h '' S) = S := by
    rw [← Set.image_comp]
    simp
  change IsOpen S
  rw [← hEq]
  have hOpenS : IsOpen (h '' S) := hIm ▸ hOpen
  exact h.symm.isOpenMap (h '' S) hOpenS

theorem isOpen_morseHandleAdjunction_lowerPart {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hr : r ≠ 0) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hcont : Continuous f) :
    IsOpen (Set.range (Handle.lower (morseAttachingEmbedding hk c ε r data hε hεr)) \
      Set.range (Handle.cell (morseAttachingEmbedding hk c ε r data hε hεr))) := by
  let h : Handle.AdjunctionSpace k (m + 1 - k) (morseAttachingEmbedding hk c ε r data hε hεr) ≃ₜ
      {x : M // x ∈ sublevel f (c - ε) ∪ Set.range (handleEmbedding hk c ε r data)} :=
    morseHandleAdjunctionHomeoUnion hk c ε r data hε hr hεr hcont
  let S : Set (Handle.AdjunctionSpace k (m + 1 - k) (morseAttachingEmbedding hk c ε r data hε hεr)) :=
    Set.range (Handle.lower (morseAttachingEmbedding hk c ε r data hε hεr)) \
      Set.range (Handle.cell (morseAttachingEmbedding hk c ε r data hε hεr))
  have hIm : h '' S = {y : {x : M // x ∈ sublevel f (c - ε) ∪
        Set.range (handleEmbedding hk c ε r data)} |
      y.1 ∈ sublevel f (c - ε) \ Set.range (handleEmbedding hk c ε r data)} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases hz.1 with ⟨x, rfl⟩
      rw [morseHandleAdjunctionHomeoUnion_lower hk c ε r data hε hr hεr hcont x]
      constructor
      · exact x.2
      · intro hy
        apply hz.2
        rcases hy with ⟨d, hd⟩
        have hiff := (handleEmbedding_mem_lower_iff hk c ε r data hε hεr d).mp (by
          rw [hd]
          exact x.2)
        have hreg : d ∈ attachingRegion k (m + 1 - k) := by
          simpa [attachingRegion] using hiff
        rcases (Set.mem_range.mp (by rw [range_attachingInclusion]; exact hreg)) with ⟨a, ha⟩
        have hxφ : x = morseAttachingEmbedding hk c ε r data hε hεr a := by
          apply Subtype.ext
          calc
            x.1 = handleEmbedding hk c ε r data d := hd.symm
            _ = handleEmbedding hk c ε r data (attachingInclusion k (m + 1 - k) a) := by
              rw [ha]
            _ = (morseAttachingEmbedding hk c ε r data hε hεr a).1 :=
              (morseAttachingEmbedding_eq_handleEmbedding hk c ε r data hε hεr a).symm
        refine ⟨d, ?_⟩
        rw [hxφ, ← ha]
        exact Handle.adjunction_coherence (morseAttachingEmbedding hk c ε r data hε hεr) a
    · intro hy
      have hyc : y = h (Handle.lower (morseAttachingEmbedding hk c ε r data hε hεr)
          ⟨y.1, hy.1⟩) := by
        apply Subtype.ext
        rw [morseHandleAdjunctionHomeoUnion_lower hk c ε r data hε hr hεr hcont ⟨y.1, hy.1⟩]
      refine ⟨h.symm y, ?_, ?_⟩
      · constructor
        · rw [hyc]
          exact ⟨⟨y.1, hy.1⟩, (h.symm_apply_apply (Handle.lower
            (morseAttachingEmbedding hk c ε r data hε hεr) ⟨y.1, hy.1⟩)).symm⟩
        · intro hl
          apply hy.2
          rcases hl with ⟨d, hd⟩
          have hy1 : y.1 = handleEmbedding hk c ε r data d := by
            have hyx : y = h (Handle.cell (morseAttachingEmbedding hk c ε r data hε hεr) d) := by
              calc
                y = h (h.symm y) := (h.apply_symm_apply y).symm
                _ = h (Handle.cell (morseAttachingEmbedding hk c ε r data hε hεr) d) := by
                  rw [hd]
            rw [hyx]
            rw [morseHandleAdjunctionHomeoUnion_cell hk c ε r data hε hr hεr hcont d]
          rw [hy1]
          exact ⟨d, rfl⟩
      · exact h.apply_symm_apply y
  have hOpen : IsOpen ({y : {x : M // x ∈ sublevel f (c - ε) ∪
        Set.range (handleEmbedding hk c ε r data)} |
      y.1 ∈ sublevel f (c - ε) \ Set.range (handleEmbedding hk c ε r data)}) := by
    have hclR : IsClosed (Set.range (handleEmbedding hk c ε r data)) :=
      isClosed_range_handleEmbedding hk c ε r data hε hεr
    have hOpenM : IsOpen (Set.compl (Set.range (handleEmbedding hk c ε r data))) :=
      hclR.isOpen_compl
    have hPre : IsOpen ((Set.compl (Set.range (handleEmbedding hk c ε r data))).preimage
        (fun y : {x : M // x ∈ sublevel f (c - ε) ∪
          Set.range (handleEmbedding hk c ε r data)} => y.1)) :=
      hOpenM.preimage continuous_subtype_val
    have hEqSet : {y : {x : M // x ∈ sublevel f (c - ε) ∪
          Set.range (handleEmbedding hk c ε r data)} |
        y.1 ∈ sublevel f (c - ε) \ Set.range (handleEmbedding hk c ε r data)} =
        {y : {x : M // x ∈ sublevel f (c - ε) ∪
          Set.range (handleEmbedding hk c ε r data)} |
        y.1 ∉ Set.range (handleEmbedding hk c ε r data)} := by
      ext y
      constructor
      · intro hy
        exact hy.2
      · intro hy
        have hyU : y.1 ∈ sublevel f (c - ε) ∪ Set.range (handleEmbedding hk c ε r data) := y.2
        rcases hyU with hsub | hrng
        · exact ⟨hsub, hy⟩
        · exact False.elim (hy hrng)
    rw [hEqSet]
    exact hPre
  have hEq : h.symm '' (h '' S) = S := by
    rw [← Set.image_comp]
    simp
  change IsOpen S
  rw [← hEq]
  have hOpenS : IsOpen (h '' S) := hIm ▸ hOpen
  exact h.symm.isOpenMap (h '' S) hOpenS

theorem isClosed_range_handleCell {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hr : r ≠ 0) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hcont : Continuous f) :
    IsClosed (Set.range (Handle.cell (morseAttachingEmbedding hk c ε r data hε hεr))) := by
  have hT2 : T2Space (Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε hεr)) :=
    (morseHandleAdjunctionHomeoUnion hk c ε r data hε hr hεr hcont).symm.t2Space
  let _ := hT2
  have hcomp : IsCompact (Set.range (Handle.cell (morseAttachingEmbedding hk c ε r data hε hεr))) := by
    rw [← Set.image_univ]
    exact (isCompact_univ.image (continuous_cell (morseAttachingEmbedding hk c ε r data hε hεr)))
  exact hcomp.isClosed

theorem isClosed_range_handleLower {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hr : r ≠ 0) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hcont : Continuous f) :
    IsClosed (Set.range (Handle.lower (morseAttachingEmbedding hk c ε r data hε hεr))) := by
  let h : Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε hεr) ≃ₜ
      {x : M // x ∈ sublevel f (c - ε) ∪ Set.range (handleEmbedding hk c ε r data)} :=
    morseHandleAdjunctionHomeoUnion hk c ε r data hε hr hεr hcont
  have hIm : h '' Set.range (Handle.lower (morseAttachingEmbedding hk c ε r data hε hεr)) =
      {y : {x : M // x ∈ sublevel f (c - ε) ∪ Set.range (handleEmbedding hk c ε r data)} |
        y.1 ∈ sublevel f (c - ε)} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases hz with ⟨x, rfl⟩
      rw [morseHandleAdjunctionHomeoUnion_lower hk c ε r data hε hr hεr hcont x]
      exact x.2
    · intro hy
      refine ⟨Handle.lower (morseAttachingEmbedding hk c ε r data hε hεr) ⟨y.1, hy⟩, ⟨⟨y.1, hy⟩, rfl⟩, ?_⟩
      apply Subtype.ext
      rw [morseHandleAdjunctionHomeoUnion_lower hk c ε r data hε hr hεr hcont ⟨y.1, hy⟩]
  have hcl : IsClosed {y : {x : M // x ∈ sublevel f (c - ε) ∪ Set.range (handleEmbedding hk c ε r data)} |
      y.1 ∈ sublevel f (c - ε)} := by
    have hcont' : Continuous f := hcont
    change IsClosed ((fun y : {x : M // x ∈ sublevel f (c - ε) ∪
      Set.range (handleEmbedding hk c ε r data)} => f y.1) ⁻¹' Set.Iic (c - ε))
    exact isClosed_Iic.preimage (hcont'.comp continuous_subtype_val)
  have hcl' : IsClosed (h '' Set.range (Handle.lower (morseAttachingEmbedding hk c ε r data hε hεr))) := by
    rw [hIm]
    exact hcl
  have hEq : h.symm '' (h '' Set.range (Handle.lower (morseAttachingEmbedding hk c ε r data hε hεr))) =
      Set.range (Handle.lower (morseAttachingEmbedding hk c ε r data hε hεr)) := by
    rw [← Set.image_comp]
    simp
  rw [← hEq]
  exact h.symm.isClosedMap (h '' Set.range (Handle.lower (morseAttachingEmbedding hk c ε r data hε hεr))) hcl'

noncomputable def morseHandleAdjunctionCellPushedChart {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hr : r ≠ 0) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hcont : Continuous f)
    (c₂ : OpenPartialHomeomorph (StandardHandle k (m + 1 - k)) (MorseHalfSpace m)) :
    OpenPartialHomeomorph (Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε hεr)) (MorseHalfSpace m) := by
  classical
  let A' : Type := Handle.AdjunctionSpace k (m + 1 - k) (morseAttachingEmbedding hk c ε r data hε hεr)
  let cr : StandardHandle k (m + 1 - k) ≃ₜ {z : A' //
      z ∈ Set.range (Handle.cell (morseAttachingEmbedding hk c ε r data hε hεr))} :=
    morseHandleAdjunctionCellRangeHomeo hk c ε r data hε hr hεr hcont
  let S : Set A' := Set.range (Handle.cell (morseAttachingEmbedding hk c ε r data hε hεr))
  let T : Set A' := Set.range (Handle.lower (morseAttachingEmbedding hk c ε r data hε hεr))
  let source : Set A' := {z : A' | ∃ hzr : z ∈ S, z ∉ T ∧ cr.symm ⟨z, hzr⟩ ∈ c₂.source}
  let target : Set (MorseHalfSpace m) := {y : MorseHalfSpace m | y ∈ c₂.target ∧ (cr (c₂.symm y)).1 ∉ T}
  have hmem : ∀ z : A', z ∈ source → z ∈ S := by
    intro z hz
    rcases hz with ⟨hzr, hzc, hz₁⟩
    exact hzr
  let toFun : A' → MorseHalfSpace m := fun z =>
    if hz : z ∈ source then c₂ (cr.symm ⟨z, hmem z hz⟩)
    else Classical.choice (show Nonempty (MorseHalfSpace m) from ⟨⟨0, by simp⟩⟩)
  let invFun : MorseHalfSpace m → A' := fun y => (cr (c₂.symm y)).1
  have htoFun : ∀ {z : A'} (hz : z ∈ source), toFun z = c₂ (cr.symm ⟨z, hmem z hz⟩) := by
    intro z hz
    dsimp [toFun]
    rw [dite_eq_left hz]
  let pe : PartialEquiv A' (MorseHalfSpace m) := by
    refine ⟨toFun, invFun, source, target, ?_, ?_, ?_, ?_⟩
    · intro z hz
      have hto := htoFun hz
      rcases hz with ⟨hzr, hzc, hz₁⟩
      rw [hto]
      refine ⟨c₂.map_source hz₁, ?_⟩
      have hc : c₂.symm (c₂ (cr.symm ⟨z, hzr⟩)) = cr.symm ⟨z, hzr⟩ := c₂.left_inv hz₁
      have hl : (cr (cr.symm ⟨z, hzr⟩)).1 = z :=
        congrArg Subtype.val (cr.apply_symm_apply ⟨z, hzr⟩)
      simpa [hc, hl, hmem] using hzc
    · intro y hy
      rcases hy with ⟨hy₁, hyc⟩
      dsimp [invFun]
      refine ⟨?_, hyc, ?_⟩
      · exact (cr (c₂.symm y)).2
      · have hback : cr.symm ⟨(cr (c₂.symm y)).1, (cr (c₂.symm y)).2⟩ = c₂.symm y :=
          cr.symm_apply_apply (c₂.symm y)
        simpa [hback] using c₂.map_target hy₁
    · intro z hz
      have hto := htoFun hz
      rcases hz with ⟨hzr, hzc, hz₁⟩
      dsimp [invFun]
      rw [hto]
      have hc : c₂.symm (c₂ (cr.symm ⟨z, hzr⟩)) = cr.symm ⟨z, hzr⟩ := c₂.left_inv hz₁
      rw [hc]
      exact congrArg Subtype.val (cr.apply_symm_apply ⟨z, hzr⟩)
    · intro y hy
      rcases hy with ⟨hy₁, hyc⟩
      have hback : cr.symm ⟨(cr (c₂.symm y)).1, (cr (c₂.symm y)).2⟩ = c₂.symm y :=
        cr.symm_apply_apply (c₂.symm y)
      have hto : toFun (invFun y) = c₂ (c₂.symm y) := by
        dsimp [invFun]
        rw [htoFun ⟨(cr (c₂.symm y)).2, hyc, by simpa [hback] using c₂.map_target hy₁⟩]
        rw [hback]
      rw [hto]
      exact c₂.right_inv hy₁
  have hcontTo : ContinuousOn toFun source := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hmain : Continuous (fun w : source => toFun (w : A')) := by
      have hmap : Continuous (fun w : source => cr.symm ⟨(w : A'), hmem (w : A') w.2⟩) :=
        cr.symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val (by intro w; exact hmem (w : A') w.2))
      have hmt : Set.MapsTo (fun w : source => cr.symm ⟨(w : A'), hmem (w : A') w.2⟩) Set.univ c₂.source := by
        intro w hw
        rcases w.2 with ⟨hzr, hzc, hz₁⟩
        simpa [hmem] using hz₁
      have hcomp : Continuous (fun w : source => c₂ (cr.symm ⟨(w : A'), hmem (w : A') w.2⟩)) := by
        have hco : ContinuousOn (fun w : source => c₂ (cr.symm ⟨(w : A'), hmem (w : A') w.2⟩)) Set.univ :=
          c₂.continuousOn.comp hmap.continuousOn hmt
        exact continuousOn_univ.mp hco
      refine hcomp.congr ?_
      intro w
      rw [htoFun w.2]
    exact hmain.congr (fun _ => rfl)
  have hcontInv : ContinuousOn invFun target := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hmain : Continuous (fun w : target => invFun (w : MorseHalfSpace m)) := by
      dsimp [invFun]
      refine continuous_subtype_val.comp ?_
      have hc₂ : Continuous (fun w : target => c₂.symm (w : MorseHalfSpace m)) :=
        (continuousOn_iff_continuous_domRestrict.mp c₂.continuousOn_invFun).comp
          (Continuous.subtype_mk continuous_subtype_val (by intro w; exact w.2.1))
      exact cr.continuous.comp hc₂
    exact hmain.congr (fun _ => rfl)
  refine ⟨⟨pe, hcontTo, hcontInv⟩, ?_, ?_⟩
  · have hOpenST : IsOpen (S \ T) :=
      isOpen_morseHandleAdjunction_cellPart hk c ε r data hε hr hεr hcont
    let sourceU : Set {z : A' // z ∈ S \ T} := {w : {z : A' // z ∈ S \ T} |
      cr.symm ⟨(w : A'), w.2.1⟩ ∈ c₂.source}
    have hSourceImage : source = (↑) '' sourceU := by
      dsimp [source, sourceU]
      ext z
      constructor
      · intro hz
        rcases hz with ⟨hzr, hzc, hz₁⟩
        refine ⟨⟨z, ⟨hzr, hzc⟩⟩, ?_, rfl⟩
        simpa using hz₁
      · rintro ⟨w, hw, rfl⟩
        refine ⟨w.2.1, w.2.2, hw⟩
    have hOpenSourceU : IsOpen sourceU := by
      have hg : Continuous (fun w : {z : A' // z ∈ S \ T} => cr.symm ⟨(w : A'), w.2.1⟩) :=
        cr.symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val (by intro w; exact w.2.1))
      change IsOpen ((fun w : {z : A' // z ∈ S \ T} => cr.symm ⟨(w : A'), w.2.1⟩) ⁻¹' c₂.source)
      exact c₂.open_source.preimage hg
    change IsOpen source
    rw [hSourceImage]
    exact hOpenST.isOpenMap_subtype_val sourceU hOpenSourceU
  · have hclT : IsClosed T :=
      isClosed_range_handleLower hk c ε r data hε hr hεr hcont
    have hOpenTc : IsOpen (Set.compl T) := hclT.isOpen_compl
    have hPre : IsOpen {y : MorseHalfSpace m | y ∈ c₂.target ∧ (cr (c₂.symm y)).1 ∈ Set.compl T} := by
      let Tc : Set (MorseHalfSpace m) := c₂.target
      have hContT : Continuous (fun y : Tc => (cr (c₂.symm y)).1) :=
        continuous_subtype_val.comp (cr.continuous.comp (continuousOn_iff_continuous_domRestrict.mp c₂.continuousOn_invFun))
      have hPreT : IsOpen {y : Tc | (cr (c₂.symm y)).1 ∈ Set.compl T} :=
        hOpenTc.preimage hContT
      have hImage : {y : MorseHalfSpace m | y ∈ c₂.target ∧ (cr (c₂.symm y)).1 ∈ Set.compl T} =
          (↑) '' {y : Tc | (cr (c₂.symm y)).1 ∈ Set.compl T} := by
        ext y
        constructor
        · intro hy
          exact ⟨⟨y, hy.1⟩, hy.2, rfl⟩
        · rintro ⟨w, hw, rfl⟩
          exact ⟨w.2, hw⟩
      rw [hImage]
      exact c₂.open_target.isOpenMap_subtype_val {y : Tc | (cr (c₂.symm y)).1 ∈ Set.compl T} hPreT
    change IsOpen target
    exact hPre

noncomputable def morseAttachingEmbeddingInverse {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (x : SublevelSpace f (c - ε))
    (hx : x ∈ Set.range (morseAttachingEmbedding hk c ε r data hε hεr)) :
    AttachingRegion k (m + 1 - k) :=
  Classical.choose hx

theorem morseAttachingEmbeddingInverse_spec {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (x : SublevelSpace f (c - ε))
    (hx : x ∈ Set.range (morseAttachingEmbedding hk c ε r data hε hεr)) :
    morseAttachingEmbedding hk c ε r data hε hεr (morseAttachingEmbeddingInverse hk c ε r data hε hεr x hx) = x :=
  Classical.choose_spec hx

theorem morseHandleAdjunction_attachingCell_eq_lower {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (x : SublevelSpace f (c - ε))
    (hx : x ∈ Set.range (morseAttachingEmbedding hk c ε r data hε hεr)) :
    Handle.cell (morseAttachingEmbedding hk c ε r data hε hεr)
      (attachingInclusion k (m + 1 - k) (morseAttachingEmbeddingInverse hk c ε r data hε hεr x hx)) =
    Handle.lower (morseAttachingEmbedding hk c ε r data hε hεr) x := by
  have hφ : morseAttachingEmbedding hk c ε r data hε hεr
      (morseAttachingEmbeddingInverse hk c ε r data hε hεr x hx) = x :=
    morseAttachingEmbeddingInverse_spec hk c ε r data hε hεr x hx
  calc
    Handle.cell (morseAttachingEmbedding hk c ε r data hε hεr)
        (attachingInclusion k (m + 1 - k) (morseAttachingEmbeddingInverse hk c ε r data hε hεr x hx)) =
        Handle.lower (morseAttachingEmbedding hk c ε r data hε hεr)
          (morseAttachingEmbedding hk c ε r data hε hεr
            (morseAttachingEmbeddingInverse hk c ε r data hε hεr x hx)) :=
      Handle.adjunction_coherence (morseAttachingEmbedding hk c ε r data hε hεr)
        (morseAttachingEmbeddingInverse hk c ε r data hε hεr x hx)
    _ = Handle.lower (morseAttachingEmbedding hk c ε r data hε hεr) x := by
      rw [hφ]

noncomputable def morseLowerAttachingChartPoint {m k : ℕ} (hk : k ≤ m + 1) (c ε : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f) (x : M) : M := by
  classical
  exact if hx : x ∈ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R} then
    data.χ (CellAttachment.modelLowerAttachingChartPoint hk ε (data.χ.symm x))
  else x

theorem morseLowerAttachingChartPoint_model_norm_sq_le {m k : ℕ} (hk : k ≤ m + 1) (c ε r : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hR : 2 * r ^ 2 ≤ data.R ^ 2)
    (hε : 0 ≤ ε)
    {x : M} (hx : x ∈ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ data.R})
    (hneg : ‖negPart hk (data.χ.symm x)‖ ≤ r)
    (hlo : 2 * ε ≤ ‖negPart hk (data.χ.symm x)‖ ^ 2) :
    morseNorm (m + 1) (data.χ.symm (morseLowerAttachingChartPoint hk c ε data x)) ^ 2 ≤
      2 * r ^ 2 := by
  have hxmem := hx
  rcases hx with ⟨y, hy, hxy⟩
  have hsymm : data.χ.symm x = y := by
    rw [← hxy]
    exact data.χ.left_inv (data.closedBall_subset_source y hy)
  simp only [morseLowerAttachingChartPoint, dite_eq_left hxmem]
  have hneg' : ‖negPart hk (CellAttachment.modelLowerAttachingChartPoint hk ε y)‖ ^ 2 ≤ r ^ 2 := by
    rw [CellAttachment.modelLowerAttachingChartPoint_negPart hk ε y]
    have hneg_r : ‖negPart hk y‖ ≤ r := by simpa [hsymm] using hneg
    have hnonneg : 0 ≤ ‖negPart hk y‖ := norm_nonneg _
    exact (sq_le_sq.mpr (by
      rw [abs_of_nonneg hnonneg, abs_of_nonneg (by linarith [hnonneg, hneg_r] : 0 ≤ r)]
      exact hneg_r))
  have hpos' : ‖posPart hk (CellAttachment.modelLowerAttachingChartPoint hk ε y)‖ ^ 2 ≤
      ‖negPart hk y‖ ^ 2 - 2 * ε := by
    by_cases hpos : posPart hk y = 0
    · have hmap : CellAttachment.modelLowerAttachingChartPoint hk ε y =
          recombine hk (negPart hk y) (Real.sqrt (‖negPart hk y‖ ^ 2 - 2 * ε) • (0 : EuclideanSpace ℝ (Fin (m + 1 - k)))) := by
        dsimp [CellAttachment.modelLowerAttachingChartPoint]
        rw [hpos]
        simp [norm_zero, inv_zero]
      rw [hmap, posPart_recombine, smul_zero, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
      have hlo' : 2 * ε ≤ ‖negPart hk y‖ ^ 2 := by simpa [hsymm] using hlo
      nlinarith only [hlo']
    · have hposn := CellAttachment.modelLowerAttachingChartPoint_posPart_norm_sq hk ε hpos (by
        simpa [hsymm] using hlo)
      rw [hposn]
  have hnorm' : morseNorm (m + 1) (CellAttachment.modelLowerAttachingChartPoint hk ε y) ^ 2 ≤
      2 * r ^ 2 := by
    have hsq := CellAttachment.morseNorm_sq_eq_negPart_add_posPart hk
      (CellAttachment.modelLowerAttachingChartPoint hk ε y)
    rw [hsq]
    have hneg_r : ‖negPart hk y‖ ≤ r := by simpa [hsymm] using hneg
    have hneg_r_sq : ‖negPart hk y‖ ^ 2 ≤ r ^ 2 := by
      have hnonneg : 0 ≤ ‖negPart hk y‖ := norm_nonneg _
      exact (sq_le_sq.mpr (by
        rw [abs_of_nonneg hnonneg, abs_of_nonneg (by linarith [hnonneg, hneg_r] : 0 ≤ r)]
        exact hneg_r))
    nlinarith only [hneg', hpos', hneg_r_sq, hε]
  have hsymm' : data.χ.symm (data.χ (CellAttachment.modelLowerAttachingChartPoint hk ε y)) =
      CellAttachment.modelLowerAttachingChartPoint hk ε y := by
    exact data.χ.left_inv (data.closedBall_subset_source (CellAttachment.modelLowerAttachingChartPoint hk ε y)
      (by
        have hle2 : 2 * r ^ 2 ≤ data.R ^ 2 := hR
        have habs := sq_le_sq.mp (le_trans hnorm' hle2)
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (le_of_lt data.radius_pos)] at habs
        exact habs))
  rw [hsymm]
  rw [hsymm']
  exact hnorm'

private theorem morseHandleAdjunctionEquivRoundedSublevelSharp_symm_rel_deep {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ R₀ R₁ η : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hδr : δ < r ^ 2) (hr : 0 < r)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hbigR : r ^ 2 + ε + δ ≤ data.R ^ 2 / 8)
    (hR : R₀ < R₁) (hR0 : 0 ≤ R₀) (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    (hR₁big : 2 * (data.R / 2) ^ 2 - 2 * ε ≤ R₁ ^ 2)
    (hR₁₂R : R₁ ≤ data.R)
    (hcont : Continuous f) (hη : r ^ 2 + δ ≤ 2 * η)
    {y : M} (hy : f y ≤ c - ε - η)
    (hy_round : morseRoundedFunction hk c ε r δ R₀ R₁ data y ≤ c) :
    (morseHandleAdjunctionEquivRoundedSublevelSharp hk c ε r δ R₀ R₁ data hε hδ hδr hr hεr' hbigR
      hR hR0 hbig hRbig hR₁big hR₁₂R hcont).symm ⟨y, hy_round⟩ =
      Handle.lower (morseAttachingEmbedding hk c ε r data hε
        (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R)))
        ⟨y, by
          have hsum : 0 ≤ r ^ 2 + δ := by positivity
          have hη0 : 0 ≤ η := by nlinarith only [hη, hsum]
          change f y ≤ c - ε
          nlinarith only [hy, hη0]⟩ := by
  have hto : (morseHandleAdjunctionEquivRoundedSublevelSharp hk c ε r δ R₀ R₁ data hε hδ hδr hr hεr'
      hbigR hR hR0 hbig hRbig hR₁big hR₁₂R hcont)
      (Handle.lower (morseAttachingEmbedding hk c ε r data hε
        (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R)))
        ⟨y, by
          have hsum : 0 ≤ r ^ 2 + δ := by positivity
          have hη0 : 0 ≤ η := by nlinarith only [hη, hsum]
          change f y ≤ c - ε
          nlinarith only [hy, hη0]⟩) = ⟨y, hy_round⟩ := by
    apply Subtype.ext
    exact morseHandleAdjunctionEquivRoundedSublevelSharp_lower hk c ε r δ R₀ R₁ η data hε hδ hδr hr
      hεr' hbigR hR hR0 hbig hRbig hR₁big hR₁₂R hcont hη (x := y) hy
  exact (congrArg (fun z => (morseHandleAdjunctionEquivRoundedSublevelSharp hk c ε r δ R₀ R₁ data
      hε hδ hδr hr hεr' hbigR hR hR0 hbig hRbig hR₁big hR₁₂R hcont).symm z) hto.symm).trans
    ((morseHandleAdjunctionEquivRoundedSublevelSharp hk c ε r δ R₀ R₁ data hε hδ hδr hr hεr' hbigR
      hR hR0 hbig hRbig hR₁big hR₁₂R hcont).left_inv
      (Handle.lower (morseAttachingEmbedding hk c ε r data hε
        (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R)))
        ⟨y, by
          have hsum : 0 ≤ r ^ 2 + δ := by positivity
          have hη0 : 0 ≤ η := by nlinarith only [hη, hsum]
          change f y ≤ c - ε
          nlinarith only [hy, hη0]⟩))

@[reducible] private noncomputable def morseHandleAdjunctionChartedSpaceSharp {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ R₀ R₁ R₁' : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hδr : δ < r ^ 2) (hr : 0 < r)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hbigR : r ^ 2 + ε + δ ≤ data.R ^ 2 / 8)
    (hR : R₀ < R₁) (hR0 : 0 ≤ R₀) (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    (hR₁big : 2 * (data.R / 2) ^ 2 - 2 * ε ≤ R₁ ^ 2)
    (hR₁₂R : R₁ ≤ data.R)
    (hR₁₂ : R₁ < R₁') (hR₁₂R' : R₁' ≤ data.R) (hR₁₂R'' : R₁' ≤ data.smoothRadius)
    (hcont : Continuous f)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hreg_f : ∀ x : M, f x = c - ε → ¬ IsCriticalPointAt I f x) :
    ChartedSpace (MorseHalfSpace m)
      (Handle.AdjunctionSpace k (m + 1 - k)
        (morseAttachingEmbedding hk c ε r data hε
          (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R)))) := by
  let _ : ChartedSpace (MorseHalfSpace m)
      (SublevelSpace (morseRoundedFunction hk c ε r δ R₀ R₁ data) c) :=
    morseRoundedSublevelChartedSpace hk c ε r δ R₀ R₁ R₁' data hε hδ hδr hR hR0 hbig
      hR₁₂ hR₁₂R' hR₁₂R'' hf hreg_f
  exact chartedSpaceOfHomeomorph
    (morseHandleAdjunctionEquivRoundedSublevelSharp hk c ε r δ R₀ R₁ data hε hδ hδr hr hεr' hbigR
      hR hR0 hbig hRbig hR₁big hR₁₂R hcont)

@[reducible] private noncomputable def morseCapRoundedLowerUnionChartedSpace {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ R₀ R₁ R₁' : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hbigR : r ^ 2 + ε + δ ≤ data.R ^ 2 / 8)
    (hR : R₀ < R₁) (hR0 : 0 ≤ R₀) (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    (hR₁big : 2 * (data.R / 2) ^ 2 - 2 * ε ≤ R₁ ^ 2)
    (hR₁₂R : R₁ ≤ data.R)
    (hR₁₂ : R₁ < R₁') (hR₁₂R' : R₁' ≤ data.R) (hR₁₂R'' : R₁' ≤ data.smoothRadius)
    (hcont : Continuous f)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hreg_f : ∀ x : M, f x = c - ε → ¬ IsCriticalPointAt I f x)
    [hk0 : NeZero k] [hcomp0 : NeZero (m + 1 - k)] :
    ChartedSpace (MorseHalfSpace m)
      ({x : M // x ∈ morseCapRoundedLowerSublevel hk c ε r δ θ data ∪
        Set.range (handleRoundEmbedding hk c ε r δ θ data)}) := by
  let _ := hk0
  let _ := hcomp0
  let _ : ChartedSpace (MorseHalfSpace m)
      (Handle.AdjunctionSpace k (m + 1 - k)
        (morseAttachingEmbedding hk c ε r data hε
          (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R)))) :=
    morseHandleAdjunctionChartedSpaceSharp hk c ε r δ R₀ R₁ R₁' data hε hδ hδr hr hεr' hbigR
      hR hR0 hbig hRbig hR₁big hR₁₂R hR₁₂ hR₁₂R' hR₁₂R'' hcont hf hreg_f
  exact chartedSpaceOfHomeomorph
    (morseHandleRoundAdjunctionHomeoCapRounded hk c ε r δ θ R₀ data hε hδ hθ hδr hθr hr
      (le_of_lt (lt_trans hεr' (by nlinarith only [data.radius_pos] : data.R / 2 < data.R)))
      hεr' hR0 (lt_of_lt_of_le hR hR₁₂R) hbig hRbig hcont).symm

private theorem morseHandleAdjunctionIsManifoldSharp {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ R₀ R₁ R₁' : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hδr : δ < r ^ 2) (hr : 0 < r)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hbigR : r ^ 2 + ε + δ ≤ data.R ^ 2 / 8)
    (hR : R₀ < R₁) (hR0 : 0 ≤ R₀) (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    (hR₁big : 2 * (data.R / 2) ^ 2 - 2 * ε ≤ R₁ ^ 2)
    (hR₁₂R : R₁ ≤ data.R)
    (hR₁₂ : R₁ < R₁') (hR₁₂R' : R₁' ≤ data.R) (hR₁₂R'' : R₁' ≤ data.smoothRadius)
    (hcont : Continuous f)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hreg_f : ∀ x : M, f x = c - ε → ¬ IsCriticalPointAt I f x) :
    @IsManifold ℝ _ (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (Handle.AdjunctionSpace k (m + 1 - k)
        (morseAttachingEmbedding hk c ε r data hε
          (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R)))) _
      (morseHandleAdjunctionChartedSpaceSharp hk c ε r δ R₀ R₁ R₁' data hε hδ hδr hr hεr' hbigR
        hR hR0 hbig hRbig hR₁big hR₁₂R hR₁₂ hR₁₂R' hR₁₂R'' hcont hf hreg_f) := by
  classical
  let _ : ChartedSpace (MorseHalfSpace m)
      (SublevelSpace (morseRoundedFunction hk c ε r δ R₀ R₁ data) c) :=
    morseRoundedSublevelChartedSpace hk c ε r δ R₀ R₁ R₁' data hε hδ hδr hR hR0 hbig
      hR₁₂ hR₁₂R' hR₁₂R'' hf hreg_f
  have hmani : @IsManifold ℝ _ (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (SublevelSpace (morseRoundedFunction hk c ε r δ R₀ R₁ data) c) _ _ :=
    morseRoundedSublevelIsManifold hk c ε r δ R₀ R₁ R₁' data hε hδ hδr hR hR0 hbig
      hR₁₂ hR₁₂R' hR₁₂R'' hf hreg_f
  let _ := hmani
  exact isManifoldOfHomeomorph (morseModelWithCornersHalfSpace m)
    (morseHandleAdjunctionEquivRoundedSublevelSharp hk c ε r δ R₀ R₁ data hε hδ hδr hr hεr' hbigR
      hR hR0 hbig hRbig hR₁big hR₁₂R hcont)

private theorem morseCapRoundedLowerUnionIsManifold {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ R₀ R₁ R₁' : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2) (hr : 0 < r)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hbigR : r ^ 2 + ε + δ ≤ data.R ^ 2 / 8)
    (hR : R₀ < R₁) (hR0 : 0 ≤ R₀) (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    (hR₁big : 2 * (data.R / 2) ^ 2 - 2 * ε ≤ R₁ ^ 2)
    (hR₁₂R : R₁ ≤ data.R)
    (hR₁₂ : R₁ < R₁') (hR₁₂R' : R₁' ≤ data.R) (hR₁₂R'' : R₁' ≤ data.smoothRadius)
    (hcont : Continuous f)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hreg_f : ∀ x : M, f x = c - ε → ¬ IsCriticalPointAt I f x)
    [NeZero k] [NeZero (m + 1 - k)] :
    @IsManifold ℝ _ (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      ({x : M // x ∈ morseCapRoundedLowerSublevel hk c ε r δ θ data ∪
        Set.range (handleRoundEmbedding hk c ε r δ θ data)}) _
      (morseCapRoundedLowerUnionChartedSpace hk c ε r δ θ R₀ R₁ R₁' data hε hδ hθ hδr hθr hr
        hεr' hbigR hR hR0 hbig hRbig hR₁big hR₁₂R hR₁₂ hR₁₂R' hR₁₂R'' hcont hf hreg_f) := by
  classical
  let _ : ChartedSpace (MorseHalfSpace m)
      (Handle.AdjunctionSpace k (m + 1 - k)
        (morseAttachingEmbedding hk c ε r data hε
          (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R)))) :=
    morseHandleAdjunctionChartedSpaceSharp hk c ε r δ R₀ R₁ R₁' data hε hδ hδr hr hεr' hbigR
      hR hR0 hbig hRbig hR₁big hR₁₂R hR₁₂ hR₁₂R' hR₁₂R'' hcont hf hreg_f
  have hmani : @IsManifold ℝ _ (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (Handle.AdjunctionSpace k (m + 1 - k)
        (morseAttachingEmbedding hk c ε r data hε
          (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R)))) _ _ :=
    morseHandleAdjunctionIsManifoldSharp hk c ε r δ R₀ R₁ R₁' data hε hδ hδr hr hεr' hbigR
      hR hR0 hbig hRbig hR₁big hR₁₂R hR₁₂ hR₁₂R' hR₁₂R'' hcont hf hreg_f
  let _ := hmani
  exact isManifoldOfHomeomorph (morseModelWithCornersHalfSpace m)
    (morseHandleRoundAdjunctionHomeoCapRounded hk c ε r δ θ R₀ data hε hδ hθ hδr hθr hr
      (le_of_lt (lt_trans hεr' (by nlinarith only [data.radius_pos] : data.R / 2 < data.R)))
      hεr' hR0 (lt_of_lt_of_le hR hR₁₂R) hbig hRbig hcont).symm

private noncomputable def morseHandleAdjunctionDiffeomorphRoundedSublevelSharp {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ R₀ R₁ R₁' : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hδr : δ < r ^ 2) (hr : 0 < r)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hbigR : r ^ 2 + ε + δ ≤ data.R ^ 2 / 8)
    (hR : R₀ < R₁) (hR0 : 0 ≤ R₀) (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    (hR₁big : 2 * (data.R / 2) ^ 2 - 2 * ε ≤ R₁ ^ 2)
    (hR₁₂R : R₁ ≤ data.R)
    (hR₁₂ : R₁ < R₁') (hR₁₂R' : R₁' ≤ data.R) (hR₁₂R'' : R₁' ≤ data.smoothRadius)
    (hcont : Continuous f)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hreg_f : ∀ x : M, f x = c - ε → ¬ IsCriticalPointAt I f x) :
    @Diffeomorph ℝ _ (MorseModel (m + 1)) _ _ (MorseModel (m + 1)) _ _
      (MorseHalfSpace m) _ (MorseHalfSpace m) _ (morseModelWithCornersHalfSpace m)
      (morseModelWithCornersHalfSpace m)
      (Handle.AdjunctionSpace k (m + 1 - k)
        (morseAttachingEmbedding hk c ε r data hε
          (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R)))) _
      (morseHandleAdjunctionChartedSpaceSharp hk c ε r δ R₀ R₁ R₁' data hε hδ hδr hr hεr' hbigR
        hR hR0 hbig hRbig hR₁big hR₁₂R hR₁₂ hR₁₂R' hR₁₂R'' hcont hf hreg_f)
      (SublevelSpace (morseRoundedFunction hk c ε r δ R₀ R₁ data) c) _
      (morseRoundedSublevelChartedSpace hk c ε r δ R₀ R₁ R₁' data hε hδ hδr hR hR0 hbig
        hR₁₂ hR₁₂R' hR₁₂R'' hf hreg_f)
      (⊤ : ℕ∞) := by
  classical
  let e : Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε
        (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R))) ≃ₜ
      SublevelSpace (morseRoundedFunction hk c ε r δ R₀ R₁ data) c :=
    morseHandleAdjunctionEquivRoundedSublevelSharp hk c ε r δ R₀ R₁ data hε hδ hδr hr hεr' hbigR
      hR hR0 hbig hRbig hR₁big hR₁₂R hcont
  let _ : ChartedSpace (MorseHalfSpace m)
      (SublevelSpace (morseRoundedFunction hk c ε r δ R₀ R₁ data) c) :=
    morseRoundedSublevelChartedSpace hk c ε r δ R₀ R₁ R₁' data hε hδ hδr hR hR0 hbig
      hR₁₂ hR₁₂R' hR₁₂R'' hf hreg_f
  let _ : ChartedSpace (MorseHalfSpace m)
      (Handle.AdjunctionSpace k (m + 1 - k)
        (morseAttachingEmbedding hk c ε r data hε
          (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R)))) :=
    morseHandleAdjunctionChartedSpaceSharp hk c ε r δ R₀ R₁ R₁' data hε hδ hδr hr hεr' hbigR
      hR hR0 hbig hRbig hR₁big hR₁₂R hR₁₂ hR₁₂R' hR₁₂R'' hcont hf hreg_f
  let _ : IsManifold (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (SublevelSpace (morseRoundedFunction hk c ε r δ R₀ R₁ data) c) :=
    morseRoundedSublevelIsManifold hk c ε r δ R₀ R₁ R₁' data hε hδ hδr hR hR0 hbig
      hR₁₂ hR₁₂R' hR₁₂R'' hf hreg_f
  refine { toEquiv := e.toEquiv, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · exact contMDiff_homeomorph_of_chartedSpaceOfHomeomorph e (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
  · exact contMDiff_homeomorph_symm_of_chartedSpaceOfHomeomorph e (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)

theorem morseHandleAdjunctionIsManifold {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ R₀ R₀' R₁' R₁'' : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hr : 0 < r) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hR0 : 0 ≤ R₀) (hR0lt : R₀ < data.R) (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    (hR : R₀' < R₁') (hR0' : 0 ≤ R₀') (hbig' : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀' ^ 2)
    (hR₁big : 2 * (data.R / 2) ^ 2 - 2 * ε ≤ R₁' ^ 2) (hR₁₂R : R₁' ≤ data.R)
    (hR₁₂ : R₁' < R₁'') (hR₁₂R'' : R₁'' ≤ data.R) (hR₁₂R''' : R₁'' ≤ data.smoothRadius)
    (hcont : Continuous f)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hreg_f : ∀ x : M, f x = c - ε → ¬ IsCriticalPointAt I f x) :
    @IsManifold ℝ _ (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (Handle.AdjunctionSpace k (m + 1 - k)
        (morseAttachingEmbedding hk c ε r data hε
          (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R)))) _
      (morseHandleAdjunctionChartedSpace hk c ε r δ θ R₀ R₀' R₁' R₁'' data hε hδ hθ hδr hθr hr
        hεr hεr' hR0 hR0lt hbig hRbig hR hR0' hbig' hR₁big hR₁₂R hR₁₂ hR₁₂R'' hR₁₂R''' hcont hf hreg_f) := by
  classical
  let _ : ChartedSpace (MorseHalfSpace m)
      (SublevelSpace (morseRoundedFunction hk c ε r δ R₀' R₁' data) c) :=
    morseRoundedSublevelChartedSpace hk c ε r δ R₀' R₁' R₁'' data hε hδ hδr hR hR0' hbig'
      hR₁₂ hR₁₂R'' hR₁₂R''' hf hreg_f
  have hmani : @IsManifold ℝ _ (MorseModel (m + 1)) _ _ (MorseHalfSpace m) _
      (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (SublevelSpace (morseRoundedFunction hk c ε r δ R₀' R₁' data) c) _ _ :=
    morseRoundedSublevelIsManifold hk c ε r δ R₀' R₁' R₁'' data hε hδ hδr hR hR0' hbig'
      hR₁₂ hR₁₂R'' hR₁₂R''' hf hreg_f
  let _ := hmani
  exact isManifoldOfHomeomorph (morseModelWithCornersHalfSpace m)
    (morseHandleAdjunctionEquivRoundedSublevel hk c ε r δ θ R₀ R₀' R₁' data hε hδ hθ hδr hθr hr
      hεr hεr' hR0 hR0lt hbig hRbig hR hR0' hbig' hR₁big hR₁₂R hcont)

noncomputable def morseHandleAdjunctionDiffeomorphRoundedSublevel {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ θ R₀ R₀' R₁' R₁'' : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 < ε) (hδ : 0 < δ) (hθ : 0 < θ) (hδr : δ < r ^ 2) (hθr : θ < r ^ 2)
    (hr : 0 < r) (hεr : Real.sqrt (2 * ε + 2 * r ^ 2) ≤ data.R)
    (hεr' : Real.sqrt (2 * ε + 2 * r ^ 2) < data.R / 2)
    (hR0 : 0 ≤ R₀) (hR0lt : R₀ < data.R) (hbig : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀ ^ 2)
    (hRbig : r ^ 2 + 2 * ε + δ ≤ (data.R / 2) ^ 2)
    (hR : R₀' < R₁') (hR0' : 0 ≤ R₀') (hbig' : 2 * (r ^ 2 + 2 * ε + δ) ≤ R₀' ^ 2)
    (hR₁big : 2 * (data.R / 2) ^ 2 - 2 * ε ≤ R₁' ^ 2) (hR₁₂R : R₁' ≤ data.R)
    (hR₁₂ : R₁' < R₁'') (hR₁₂R'' : R₁'' ≤ data.R) (hR₁₂R''' : R₁'' ≤ data.smoothRadius)
    (hcont : Continuous f)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hreg_f : ∀ x : M, f x = c - ε → ¬ IsCriticalPointAt I f x)
    :
    @Diffeomorph ℝ _ (MorseModel (m + 1)) _ _ (MorseModel (m + 1)) _ _
      (MorseHalfSpace m) _ (MorseHalfSpace m) _ (morseModelWithCornersHalfSpace m)
      (morseModelWithCornersHalfSpace m)
      (Handle.AdjunctionSpace k (m + 1 - k)
        (morseAttachingEmbedding hk c ε r data hε
          (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R)))) _
      (morseHandleAdjunctionChartedSpace hk c ε r δ θ R₀ R₀' R₁' R₁'' data hε hδ hθ hδr hθr hr
        hεr hεr' hR0 hR0lt hbig hRbig hR hR0' hbig' hR₁big hR₁₂R hR₁₂ hR₁₂R'' hR₁₂R''' hcont hf hreg_f)
      (SublevelSpace (morseRoundedFunction hk c ε r δ R₀' R₁' data) c) _
      (morseRoundedSublevelChartedSpace hk c ε r δ R₀' R₁' R₁'' data hε hδ hδr hR hR0' hbig'
        hR₁₂ hR₁₂R'' hR₁₂R''' hf hreg_f)
      (⊤ : ℕ∞) := by
  classical
  let e : Handle.AdjunctionSpace k (m + 1 - k)
      (morseAttachingEmbedding hk c ε r data hε
        (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R))) ≃ₜ
      SublevelSpace (morseRoundedFunction hk c ε r δ R₀' R₁' data) c :=
    morseHandleAdjunctionEquivRoundedSublevel hk c ε r δ θ R₀ R₀' R₁' data hε hδ hθ hδr
      hθr hr hεr hεr' hR0 hR0lt hbig hRbig hR hR0' hbig' hR₁big hR₁₂R hcont
  let _ : ChartedSpace (MorseHalfSpace m)
      (SublevelSpace (morseRoundedFunction hk c ε r δ R₀' R₁' data) c) :=
    morseRoundedSublevelChartedSpace hk c ε r δ R₀' R₁' R₁'' data hε hδ hδr hR hR0' hbig'
      hR₁₂ hR₁₂R'' hR₁₂R''' hf hreg_f
  let _ : ChartedSpace (MorseHalfSpace m)
      (Handle.AdjunctionSpace k (m + 1 - k)
        (morseAttachingEmbedding hk c ε r data hε
          (le_trans (le_of_lt hεr') (by nlinarith only [data.radius_pos] : data.R / 2 ≤ data.R)))) :=
    morseHandleAdjunctionChartedSpace hk c ε r δ θ R₀ R₀' R₁' R₁'' data hε hδ hθ hδr hθr hr
      hεr hεr' hR0 hR0lt hbig hRbig hR hR0' hbig' hR₁big hR₁₂R hR₁₂ hR₁₂R'' hR₁₂R''' hcont hf hreg_f
  let _ : IsManifold (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
      (SublevelSpace (morseRoundedFunction hk c ε r δ R₀' R₁' data) c) :=
    morseRoundedSublevelIsManifold hk c ε r δ R₀' R₁' R₁'' data hε hδ hδr hR hR0' hbig'
      hR₁₂ hR₁₂R'' hR₁₂R''' hf hreg_f
  refine { toEquiv := e.toEquiv, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · exact contMDiff_homeomorph_of_chartedSpaceOfHomeomorph e (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)
  · exact contMDiff_homeomorph_symm_of_chartedSpaceOfHomeomorph e (morseModelWithCornersHalfSpace m) (⊤ : ℕ∞)

/-! ## The flow in the chart and the deep sublevel -/

theorem morseAttachedUnstretchInChart {m k : ℕ} (hk : k ≤ m + 1) (c ε r δ : ℝ)
    {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless]
    [IsManifold I (↑(⊤ : ℕ∞) : WithTop ℕ∞) M] {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, MorseModel (m + 1))) ∞
      (fun x : M => (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : IsCompact (tsupport v))
    {y : MorseModel (m + 1)} {a b : ℝ}
    (hchartField : ∀ t ∈ Set.Ioo a b,
      v (data.χ (modelFlow hk t y)) =
        mfderiv 𝓘(ℝ, MorseModel (m + 1)) I data.χ (modelFlow hk t y)
          (modelFlowField hk (modelFlow hk t y)))
    (hδ0 : 0 < δ) (hδr : δ < r ^ 2)
    (hstay : ∀ t ∈ Set.Ioo a b, ‖modelFlow hk t y‖ < data.smoothRadius)
    (hpos : ∀ t ∈ Set.Ioo a b, posPart hk (modelFlow hk t y) ≠ 0)
    (ha : a < 0) (hb : 0 < b)
    (htime : CellAttachment.modelAttachedUnstretchTime hk ε r δ y ∈ Set.Ioo a b) :
    curveAt v (exists_globalIntegralCurve_of_compactSupport v hv hsupp) (data.χ y)
      (CellAttachment.modelAttachedUnstretchTime hk ε r δ y) =
      data.χ (CellAttachment.modelAttachedUnstretch hk ε r δ y) := by
  have hflow := morseFlowInChart (hk := hk) (c := c) (data := data) (v := v) (hv := hv)
    (hsupp := hsupp) y (a := a) (b := b) (hchartField := hchartField)
    ha hb
    (hstay := hstay) (hpos := hpos)
    (CellAttachment.modelAttachedUnstretchTime hk ε r δ y) htime
  rw [hflow]
  rw [← CellAttachment.modelAttachedUnstretch_eq_modelFlow hk ε r δ hδ0 hδr y]

private lemma affine_interp_le_of_endpoints_le {a b s η : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ha : a ≤ -η) (hb : b ≤ -η) : (1 - s) * a + s * b ≤ -η := by
  have hc0 : 0 ≤ 1 - s := by linarith
  have h1 : (1 - s) * a ≤ (1 - s) * (-η) := mul_le_mul_of_nonneg_left ha hc0
  have h2 : s * b ≤ s * (-η) := mul_le_mul_of_nonneg_left hb hs0
  nlinarith

private lemma abs_gt_of_le_neg {a η ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (hηε₀ : 2 * ε₀ < η) (ha : a ≤ -η) :
    2 * ε₀ < |a| := by
  have hneg : a < 0 := by nlinarith only [hηε₀, ha, hε₀]
  rw [abs_of_neg hneg]
  nlinarith only [hηε₀, ha]

theorem morseSublevelIsotopyFamily_le_neg_eta_of_deep {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ R₀ R₁ R₁' η : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hR₁₂ : R₁ < R₁') (hR₁₂R : R₁' ≤ data.R)
    (hη : r ^ 2 + δ ≤ 2 * η)
    {x : M} (hx : f x ≤ c - ε - η) :
    ∀ s : ℝ, s ∈ Set.Icc 0 1 →
      morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s x ≤ -η := by
  intro s hs
  by_cases hb : x ∈ data.χ '' {y : MorseModel (m + 1) | morseNorm (m + 1) y ≤ R₁}
  · rcases hb with ⟨y, hy, hxy⟩
    have hsrc : y ∈ data.χ.source := data.closedBall_subset_source y (le_trans hy (le_trans (le_of_lt hR₁₂) hR₁₂R))
    have hsymm : data.χ.symm x = y := by
      rw [← hxy]
      exact data.χ.left_inv hsrc
    have hyRs : morseNorm (m + 1) y < data.R :=
      lt_of_lt_of_le (lt_of_le_of_lt hy hR₁₂) hR₁₂R
    have hN : f x = morseNormalForm hk c y := by
      rw [← hxy]
      exact data.normalForm_on y (le_of_lt hyRs)
    have hNle : morseNormalForm hk c y ≤ c - ε - η := by
      rwa [hN] at hx
    have hneg : r ^ 2 + 2 * ε + δ ≤ ‖negPart hk y‖ ^ 2 := by
      rw [morseNormalForm_split] at hNle
      have h : ‖posPart hk y‖ ^ 2 ≤ ‖negPart hk y‖ ^ 2 - 2 * ε - 2 * η := by nlinarith
      nlinarith only [h, hη]
    have hround : morseRoundedFunction hk c ε r δ R₀ R₁ data x = morseNormalForm hk c y + ε := by
      have hmod := morseRoundedFunction_eq_model_of_mem_closedBall hk c ε r δ R₀ R₁ data ⟨y, hy, hxy⟩
      have hmod' : CellAttachment.modelRoundedFunction hk c ε r δ R₀ R₁ (data.χ.symm x) =
          morseNormalForm hk c y + ε := by
        rw [hsymm]
        exact CellAttachment.modelRoundedFunction_eq_morse_add_eps_of_negPart_large hk c ε r δ R₀ R₁
          hδ hneg
      rw [hmod]
      exact hmod'
    have hF0le : morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data 0 x ≤ -η := by
      dsimp [morseSublevelIsotopyFamily]
      rw [hround]
      nlinarith only [hNle]
    have hF1le : morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data 1 x ≤ -η := by
      dsimp [morseSublevelIsotopyFamily]
      nlinarith only [hx, hε]
    have hFs : morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s x =
        (1 - s) * morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data 0 x +
          s * morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data 1 x := by
      dsimp [morseSublevelIsotopyFamily]
      ring
    have hFsle : morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s x ≤ -η := by
      rw [hFs]
      exact affine_interp_le_of_endpoints_le hs.1 hs.2 hF0le hF1le
    exact hFsle
  · have hround : morseRoundedFunction hk c ε r δ R₀ R₁ data x = f x + ε :=
      morseRoundedFunction_eq_f_add_eps_of_not_mem_closedBall hk c ε r δ R₀ R₁ data hb
    have hF0le : morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data 0 x ≤ -η := by
      dsimp [morseSublevelIsotopyFamily]
      rw [hround]
      nlinarith only [hx]
    have hF1le : morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data 1 x ≤ -η := by
      dsimp [morseSublevelIsotopyFamily]
      nlinarith only [hx, hε]
    have hFs : morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s x =
        (1 - s) * morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data 0 x +
          s * morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data 1 x := by
      dsimp [morseSublevelIsotopyFamily]
      ring
    have hFsle : morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s x ≤ -η := by
      rw [hFs]
      exact affine_interp_le_of_endpoints_le hs.1 hs.2 hF0le hF1le
    exact hFsle

theorem morseSublevelIsotopyFamily_strip_of_deep {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ R₀ R₁ R₁' η ε₀ : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hR₁₂ : R₁ < R₁') (hR₁₂R : R₁' ≤ data.R)
    (hη : r ^ 2 + δ ≤ 2 * η) (hηε₀ : 2 * ε₀ < η) (hε₀ : 0 ≤ ε₀)
    {x : M} (hx : f x ≤ c - ε - η) :
    ∀ s : ℝ, s ∈ Set.Icc 0 1 →
      2 * ε₀ < |morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data s x| := by
  intro s hs
  exact abs_gt_of_le_neg hε₀ hηε₀
    (morseSublevelIsotopyFamily_le_neg_eta_of_deep hk c ε r δ R₀ R₁ R₁' η data
      hε hδ hR₁₂ hR₁₂R hη hx s hs)

theorem morseSublevelIsotopyFamily_sign_deep {m k : ℕ} (hk : k ≤ m + 1)
    (c ε r δ R₀ R₁ R₁' η : ℝ) {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
    [ChartedSpace H M]
    {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : M → ℝ}
    (data : MorseChart (m + 1) k hk c I f)
    (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hR₁₂ : R₁ < R₁') (hR₁₂R : R₁' ≤ data.R)
    (hη : r ^ 2 + δ ≤ 2 * η)
    {x : M} (hx : f x ≤ c - ε - η) :
    (morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data 0 x ≤ 0 ↔
      morseSublevelIsotopyFamily hk c ε r δ R₀ R₁ data 1 x ≤ 0) := by
  have hη0 : 0 ≤ η := by
    have hpos : 0 < r ^ 2 + δ := by positivity
    nlinarith only [hη, hpos]
  have h0 := morseSublevelIsotopyFamily_le_neg_eta_of_deep hk c ε r δ R₀ R₁ R₁' η data
    hε hδ hR₁₂ hR₁₂R hη hx 0 (by norm_num)
  have h1 := morseSublevelIsotopyFamily_le_neg_eta_of_deep hk c ε r δ R₀ R₁ R₁' η data
    hε hδ hR₁₂ hR₁₂R hη hx 1 (by norm_num)
  constructor
  · intro _
    exact h1.trans (neg_nonpos.mpr hη0)
  · intro _
    exact h0.trans (neg_nonpos.mpr hη0)

end ManifoldCellAttachment

end
end DifferentialGeometry.Topology.Morse

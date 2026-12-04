/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.RefinedEndpoint.GramCache

/-!
# Exact checks of cached Gram intervals

The stored integer intervals are checked against direct evaluation of the Fourier
Gram numerators in blocks of 64 lags. The checks cover lags 0 through 895 for the
eta–eta pair, lags 640 through 703 for the eta–scaled multiplier pair, and lags
0 through 319 and 640 through 1023 for the scaled multiplier–eta pair.
-/

public section

namespace ConsensusADMM.RefinedEndpoint.Certificate

set_option maxRecDepth 8192 in
/-- The cached and directly evaluated integer Gram numerator intervals agree for the
eta–eta block at lags 0 through 63. -/
theorem cachedGramNumerator_eq_ff0 : ∀ i : Fin 64,
    cachedGramNumerator false false (0 + i) =
      gramNumerator false false (0 + i) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- The cached and directly evaluated integer Gram numerator intervals agree for the
eta–eta block at lags 64 through 127. -/
theorem cachedGramNumerator_eq_ff1 : ∀ i : Fin 64,
    cachedGramNumerator false false (64 + i) =
      gramNumerator false false (64 + i) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- The cached and directly evaluated integer Gram numerator intervals agree for the
eta–eta block at lags 128 through 191. -/
theorem cachedGramNumerator_eq_ff2 : ∀ i : Fin 64,
    cachedGramNumerator false false (128 + i) =
      gramNumerator false false (128 + i) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- The cached and directly evaluated integer Gram numerator intervals agree for the
eta–eta block at lags 192 through 255. -/
theorem cachedGramNumerator_eq_ff3 : ∀ i : Fin 64,
    cachedGramNumerator false false (192 + i) =
      gramNumerator false false (192 + i) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- The cached and directly evaluated integer Gram numerator intervals agree for the
eta–eta block at lags 256 through 319. -/
theorem cachedGramNumerator_eq_ff4 : ∀ i : Fin 64,
    cachedGramNumerator false false (256 + i) =
      gramNumerator false false (256 + i) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- The cached and directly evaluated integer Gram numerator intervals agree for the
eta–eta block at lags 320 through 383. -/
theorem cachedGramNumerator_eq_ff5 : ∀ i : Fin 64,
    cachedGramNumerator false false (320 + i) =
      gramNumerator false false (320 + i) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- The cached and directly evaluated integer Gram numerator intervals agree for the
eta–eta block at lags 384 through 447. -/
theorem cachedGramNumerator_eq_ff6 : ∀ i : Fin 64,
    cachedGramNumerator false false (384 + i) =
      gramNumerator false false (384 + i) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- The cached and directly evaluated integer Gram numerator intervals agree for the
eta–eta block at lags 448 through 511. -/
theorem cachedGramNumerator_eq_ff7 : ∀ i : Fin 64,
    cachedGramNumerator false false (448 + i) =
      gramNumerator false false (448 + i) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- The cached and directly evaluated integer Gram numerator intervals agree for the
eta–eta block at lags 512 through 575. -/
theorem cachedGramNumerator_eq_ff8 : ∀ i : Fin 64,
    cachedGramNumerator false false (512 + i) =
      gramNumerator false false (512 + i) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- The cached and directly evaluated integer Gram numerator intervals agree for the
eta–eta block at lags 576 through 639. -/
theorem cachedGramNumerator_eq_ff9 : ∀ i : Fin 64,
    cachedGramNumerator false false (576 + i) =
      gramNumerator false false (576 + i) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- The cached and directly evaluated integer Gram numerator intervals agree for the
eta–eta block at lags 640 through 703. -/
theorem cachedGramNumerator_eq_ff10 : ∀ i : Fin 64,
    cachedGramNumerator false false (640 + i) =
      gramNumerator false false (640 + i) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- The cached and directly evaluated integer Gram numerator intervals agree for the
eta–eta block at lags 704 through 767. -/
theorem cachedGramNumerator_eq_ff11 : ∀ i : Fin 64,
    cachedGramNumerator false false (704 + i) =
      gramNumerator false false (704 + i) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- The cached and directly evaluated integer Gram numerator intervals agree for the
eta–eta block at lags 768 through 831. -/
theorem cachedGramNumerator_eq_ff12 : ∀ i : Fin 64,
    cachedGramNumerator false false (768 + i) =
      gramNumerator false false (768 + i) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- The cached and directly evaluated integer Gram numerator intervals agree for the
eta–eta block at lags 832 through 895. -/
theorem cachedGramNumerator_eq_ff13 : ∀ i : Fin 64,
    cachedGramNumerator false false (832 + i) =
      gramNumerator false false (832 + i) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- The cached and directly evaluated integer Gram numerator intervals agree for the
ordered eta and scaled-multiplier pair at lags 640 through 703. -/
theorem cachedGramNumerator_eq_ft10 : ∀ i : Fin 64,
    cachedGramNumerator false true (640 + i) =
      gramNumerator false true (640 + i) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- The cached and directly evaluated integer Gram numerator intervals agree for the
ordered scaled-multiplier and eta pair at lags 0 through 63. Lean's kernel verifies the equality. -/
theorem cachedGramNumerator_eq_tf0 : ∀ i : Fin 64,
    cachedGramNumerator true false (0 + i) =
      gramNumerator true false (0 + i) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- The cached and directly evaluated integer Gram numerator intervals agree for the
ordered scaled-multiplier and eta pair at lags 64 through 127. Lean's kernel verifies
the equality independently of the Python cache generator. -/
theorem cachedGramNumerator_eq_tf1 : ∀ i : Fin 64,
    cachedGramNumerator true false (64 + i) =
      gramNumerator true false (64 + i) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- The cached and directly evaluated integer Gram numerator intervals agree for the
ordered scaled-multiplier and eta pair at lags 128 through 191. Lean's kernel verifies
the equality independently of the Python cache generator. -/
theorem cachedGramNumerator_eq_tf2 : ∀ i : Fin 64,
    cachedGramNumerator true false (128 + i) =
      gramNumerator true false (128 + i) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- The cached and directly evaluated integer Gram numerator intervals agree for the
ordered scaled-multiplier and eta pair at lags 192 through 255. Lean's kernel verifies
the equality independently of the Python cache generator. -/
theorem cachedGramNumerator_eq_tf3 : ∀ i : Fin 64,
    cachedGramNumerator true false (192 + i) =
      gramNumerator true false (192 + i) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- The cached and directly evaluated integer Gram numerator intervals agree for the
ordered scaled-multiplier and eta pair at lags 256 through 319. Lean's kernel verifies
the equality independently of the Python cache generator. -/
theorem cachedGramNumerator_eq_tf4 : ∀ i : Fin 64,
    cachedGramNumerator true false (256 + i) =
      gramNumerator true false (256 + i) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- The cached and directly evaluated integer Gram numerator intervals agree for the
ordered scaled-multiplier and eta pair at lags 640 through 703. Lean's kernel verifies
the equality independently of the Python cache generator. -/
theorem cachedGramNumerator_eq_tf10 : ∀ i : Fin 64,
    cachedGramNumerator true false (640 + i) =
      gramNumerator true false (640 + i) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- The cached and directly evaluated integer Gram numerator intervals agree for the
ordered scaled-multiplier and eta pair at lags 704 through 767. -/
theorem cachedGramNumerator_eq_tf11 : ∀ i : Fin 64,
    cachedGramNumerator true false (704 + i) =
      gramNumerator true false (704 + i) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- The cached and directly evaluated integer Gram numerator intervals agree for the
ordered scaled-multiplier and eta pair at lags 768 through 831. -/
theorem cachedGramNumerator_eq_tf12 : ∀ i : Fin 64,
    cachedGramNumerator true false (768 + i) =
      gramNumerator true false (768 + i) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- The cached and directly evaluated integer Gram numerator intervals agree for the
ordered scaled-multiplier and eta pair at lags 832 through 895. Lean's kernel verifies
the equality independently of the Python cache generator. -/
theorem cachedGramNumerator_eq_tf13 : ∀ i : Fin 64,
    cachedGramNumerator true false (832 + i) =
      gramNumerator true false (832 + i) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- The cached and directly evaluated integer Gram numerator intervals agree for the
ordered scaled-multiplier and eta pair at lags 960 through 1023. Lean's kernel verifies
the equality independently of the Python cache generator. -/
theorem cachedGramNumerator_eq_tf15 : ∀ i : Fin 64,
    cachedGramNumerator true false (960 + i) =
      gramNumerator true false (960 + i) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- The stored and directly evaluated Gram numerators agree for lags 896 through 959. -/
theorem cachedGramNumerator_eq_tf14 : ∀ i : Fin 64,
    cachedGramNumerator true false (896 + i) =
      gramNumerator true false (896 + i) := by
  decide +kernel

end ConsensusADMM.RefinedEndpoint.Certificate

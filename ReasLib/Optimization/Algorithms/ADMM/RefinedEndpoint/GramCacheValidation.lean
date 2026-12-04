/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.RefinedEndpoint.GramCache

/-!
# Validation of the remaining period-1024 Gram intervals

These finite checks identify the cached numerator intervals with direct evaluation
for the scaled-multiplier pair at every lag. They also check the last two eta–eta
blocks and the remaining blocks for both orders of the mixed pair, complementing
the checks in `GramCacheCorrectness`.
-/

@[expose] public section

set_option maxRecDepth 8192

namespace ConsensusADMM.RefinedEndpoint.Certificate

/-- The cached integer Gram numerator intervals agree with direct evaluation at lags 896 through 959
when both Boolean flags are false. -/
theorem gramCacheFF14 : ∀ i : Fin 64,
    cachedGramNumerator false false (896 + i) =
      gramNumerator false false (896 + i) := by
  decide +kernel

/-- The cached integer Gram numerator intervals agree with direct evaluation at lags 960 through 1023
when both Boolean flags are false. -/
theorem gramCacheFF15 : ∀ i : Fin 64,
    cachedGramNumerator false false (960 + i) =
      gramNumerator false false (960 + i) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- The cached and directly evaluated integer Gram numerator intervals agree for the
ordered eta and scaled-multiplier pair at lags 0 through 63. -/
theorem cachedGramNumerator_eq_ft0 : ∀ i : Fin 64,
    cachedGramNumerator false true (0 + i) =
      gramNumerator false true (0 + i) := by
  decide +kernel

/-- The cached and directly evaluated integer Gram numerator intervals agree for the
ordered eta and scaled-multiplier pair at lags 64 through 127. Kernel reduction checks
the equality independently of the Python cache generator. -/
theorem cachedGramNumerator_eq_ft1 : ∀ i : Fin 64,
    cachedGramNumerator false true (64 + i) =
      gramNumerator false true (64 + i) := by
  decide +kernel

/-- The cached and directly evaluated integer Gram numerator intervals agree for the
ordered eta and scaled-multiplier pair at lags 128 through 191. Kernel reduction checks
the equality independently of the Python cache generator. -/
theorem cachedGramNumerator_eq_ft2 : ∀ i : Fin 64,
    cachedGramNumerator false true (128 + i) =
      gramNumerator false true (128 + i) := by
  decide +kernel

/-- The cached and directly evaluated integer Gram numerator intervals agree for the
ordered eta and scaled-multiplier pair at lags 192 through 255. Kernel reduction checks
the equality independently of the Python cache generator. -/
theorem cachedGramNumerator_eq_ft3 : ∀ i : Fin 64,
    cachedGramNumerator false true (192 + i) =
      gramNumerator false true (192 + i) := by
  decide +kernel

/-- The cached and directly evaluated integer Gram numerator intervals agree at lags 256 through
319 for the ordered eta and scaled-multiplier flags `(false, true)`. Kernel reduction checks the
equality independently of the Python cache generator. -/
theorem cachedGramNumerator_eq_ft4 : ∀ i : Fin 64,
    cachedGramNumerator false true (256 + i) =
      gramNumerator false true (256 + i) := by
  decide +kernel

/-- The cached and directly evaluated integer Gram numerator intervals agree for the
ordered eta and scaled-multiplier pair at lags 320 through 383. Kernel reduction checks
the equality independently of the Python cache generator. -/
theorem cachedGramNumerator_eq_ft5 : ∀ i : Fin 64,
    cachedGramNumerator false true (320 + i) =
      gramNumerator false true (320 + i) := by
  decide +kernel

/-- The cached and directly evaluated integer Gram numerator intervals agree for the
ordered eta and scaled-multiplier pair at lags 384 through 447. Kernel reduction checks
the equality independently of the Python cache generator. -/
theorem cachedGramNumerator_eq_ft6 : ∀ i : Fin 64,
    cachedGramNumerator false true (384 + i) =
      gramNumerator false true (384 + i) := by
  decide +kernel

/-- The cached and directly evaluated integer Gram numerator intervals agree for the
ordered eta and scaled-multiplier pair at lags 448 through 511. Kernel reduction checks
the equality independently of the Python cache generator. -/
theorem cachedGramNumerator_eq_ft7 : ∀ i : Fin 64,
    cachedGramNumerator false true (448 + i) =
      gramNumerator false true (448 + i) := by
  decide +kernel

/-- The cached and directly evaluated integer Gram numerator intervals agree at lags 512 through
575 for the ordered eta and scaled-multiplier flags `(false, true)`. Kernel reduction checks
the equality independently of the Python cache generator. -/
theorem cachedGramNumerator_eq_ft8 : ∀ i : Fin 64,
    cachedGramNumerator false true (512 + i) =
      gramNumerator false true (512 + i) := by
  decide +kernel

/-- The cached and directly evaluated integer Gram numerator intervals agree at lags 576 through
639 for the ordered eta and scaled-multiplier flags `(false, true)`. Kernel reduction checks
the equality independently of the Python cache generator. -/
theorem cachedGramNumerator_eq_ft9 : ∀ i : Fin 64,
    cachedGramNumerator false true (576 + i) =
      gramNumerator false true (576 + i) := by
  decide +kernel

/-- The cached and directly evaluated integer Gram numerator intervals agree for the
ordered eta and scaled-multiplier pair at lags 704 through 767. Kernel reduction checks
the equality independently of the Python cache generator. -/
theorem cachedGramNumerator_eq_ft11 : ∀ i : Fin 64,
    cachedGramNumerator false true (704 + i) =
      gramNumerator false true (704 + i) := by
  decide +kernel

/-- The cached and directly evaluated integer Gram numerator intervals agree for the
ordered eta and scaled-multiplier pair at lags 768 through 831. Kernel reduction checks
the equality independently of the Python cache generator. -/
theorem cachedGramNumerator_eq_ft12 : ∀ i : Fin 64,
    cachedGramNumerator false true (768 + i) =
      gramNumerator false true (768 + i) := by
  decide +kernel

/-- The cached and directly evaluated integer Gram numerator intervals agree for the
ordered eta and scaled-multiplier pair at lags 832 through 895. Kernel reduction checks
the equality independently of the Python cache generator. -/
theorem cachedGramNumerator_eq_ft13 : ∀ i : Fin 64,
    cachedGramNumerator false true (832 + i) =
      gramNumerator false true (832 + i) := by
  decide +kernel

/-- The cached and directly evaluated integer Gram numerator intervals agree for the
ordered eta and scaled-multiplier pair at lags 896 through 959. Kernel reduction checks
the equality independently of the Python cache generator. -/
theorem cachedGramNumerator_eq_ft14 : ∀ i : Fin 64,
    cachedGramNumerator false true (896 + i) =
      gramNumerator false true (896 + i) := by
  decide +kernel

/-- The cached and directly evaluated integer Gram numerator intervals agree at lags 960 through
1023 for the ordered eta and scaled-multiplier flags `(false, true)`. Kernel reduction checks the
equality independently of the Python cache generator. -/
theorem cachedGramNumerator_eq_ft15 : ∀ i : Fin 64,
    cachedGramNumerator false true (960 + i) =
      gramNumerator false true (960 + i) := by
  decide +kernel

/-- The cached and directly evaluated integer Gram numerator intervals agree for the
ordered scaled-multiplier and eta pair at lags 320 through 383. Kernel reduction checks
the equality independently of the Python cache generator. -/
theorem cachedGramNumerator_eq_tf5 : ∀ i : Fin 64,
    cachedGramNumerator true false (320 + i) =
      gramNumerator true false (320 + i) := by
  decide +kernel

/-- The cached and directly evaluated integer Gram numerator intervals agree for the
ordered scaled-multiplier and eta pair at lags 384 through 447. Kernel reduction checks
the equality independently of the Python cache generator. -/
theorem cachedGramNumerator_eq_tf6 : ∀ i : Fin 64,
    cachedGramNumerator true false (384 + i) =
      gramNumerator true false (384 + i) := by
  decide +kernel

/-- The cached and directly evaluated integer Gram numerator intervals agree at lags 448
through 511 for the ordered Boolean flags `(true, false)`. Kernel reduction checks
the equality independently of the Python cache generator. -/
theorem cachedGramNumerator_eq_tf7 : ∀ i : Fin 64,
    cachedGramNumerator true false (448 + i) =
      gramNumerator true false (448 + i) := by
  decide +kernel

/-- The cached and directly evaluated integer Gram numerator intervals agree at lags 512
through 575 for the ordered Boolean flags `(true, false)`. -/
theorem cachedGramNumerator_eq_tf8 : ∀ i : Fin 64,
    cachedGramNumerator true false (512 + i) =
      gramNumerator true false (512 + i) := by
  decide +kernel

/-- The cached and directly evaluated integer Gram numerator intervals agree for the
ordered scaled-multiplier and eta pair at lags 576 through 639. -/
theorem cachedGramNumerator_eq_tf9 : ∀ i : Fin 64,
    cachedGramNumerator true false (576 + i) =
      gramNumerator true false (576 + i) := by
  decide +kernel

/-- The cached and directly evaluated integer Gram numerator intervals agree for the
ordered scaled-multiplier pair at lags 0 through 63. Kernel reduction checks the
equality independently of the Python cache generator. -/
theorem cachedGramNumerator_eq_tt0 : ∀ i : Fin 64,
    cachedGramNumerator true true (0 + i) =
      gramNumerator true true (0 + i) := by
  decide +kernel

/-- The cached and directly evaluated integer Gram numerator intervals agree for the
ordered scaled-multiplier pair at lags 64 through 127. Kernel reduction checks the
equality independently of the Python cache generator. -/
theorem cachedGramNumerator_eq_tt1 : ∀ i : Fin 64,
    cachedGramNumerator true true (64 + i) =
      gramNumerator true true (64 + i) := by
  decide +kernel

/-- The cached and directly evaluated integer Gram numerator intervals agree for the
scaled-multiplier pair at lags 128 through 191. Kernel reduction checks the equality
independently of the Python cache generator. -/
theorem cachedGramNumerator_eq_tt2 : ∀ i : Fin 64,
    cachedGramNumerator true true (128 + i) =
      gramNumerator true true (128 + i) := by
  decide +kernel

/-- The cached and directly evaluated integer Gram numerator intervals agree for the
scaled-multiplier pair at lags 192 through 255. Kernel reduction checks the equality
independently of the Python cache generator. -/
theorem cachedGramNumerator_eq_tt3 : ∀ i : Fin 64,
    cachedGramNumerator true true (192 + i) =
      gramNumerator true true (192 + i) := by
  decide +kernel

/-- The cached and directly evaluated integer Gram numerator intervals agree at lags 256 through
319 when both flags select the scaled multiplier. Kernel reduction checks the equality
independently of the Python cache generator. -/
theorem cachedGramNumerator_eq_tt4 : ∀ i : Fin 64,
    cachedGramNumerator true true (256 + i) =
      gramNumerator true true (256 + i) := by
  decide +kernel

/-- The cached and directly evaluated integer Gram numerator intervals agree for the
ordered scaled-multiplier pair at lags 320 through 383. Kernel reduction checks the
equality independently of the Python cache generator. -/
theorem cachedGramNumerator_eq_tt5 : ∀ i : Fin 64,
    cachedGramNumerator true true (320 + i) =
      gramNumerator true true (320 + i) := by
  decide +kernel

/-- The cached and directly evaluated integer Gram numerator intervals agree for the
scaled-multiplier pair at lags 384 through 447. Kernel reduction checks the equality
independently of the Python cache generator. -/
theorem cachedGramNumerator_eq_tt6 : ∀ i : Fin 64,
    cachedGramNumerator true true (384 + i) =
      gramNumerator true true (384 + i) := by
  decide +kernel

/-- The cached and directly evaluated integer Gram numerator intervals agree at lags 448 through
511 for the scaled-multiplier pair `(true, true)`. Kernel reduction checks the equality
independently of the Python cache generator. -/
theorem cachedGramNumerator_eq_tt7 : ∀ i : Fin 64,
    cachedGramNumerator true true (448 + i) =
      gramNumerator true true (448 + i) := by
  decide +kernel

/-- The cached and directly evaluated integer Gram numerator intervals agree at lags 512 through
575 for the scaled-multiplier pair. Kernel reduction checks the equality independently of the
Python cache generator. -/
theorem cachedGramNumerator_eq_tt8 : ∀ i : Fin 64,
    cachedGramNumerator true true (512 + i) =
      gramNumerator true true (512 + i) := by
  decide +kernel

/-- The cached and directly evaluated integer Gram numerator intervals agree at lags 576 through
639 for the scaled-multiplier pair. Kernel reduction checks the equality independently of the
Python cache generator. -/
theorem cachedGramNumerator_eq_tt9 : ∀ i : Fin 64,
    cachedGramNumerator true true (576 + i) =
      gramNumerator true true (576 + i) := by
  decide +kernel

/-- The cached and directly evaluated integer Gram numerator intervals agree at lags 640 through
703 when both scaled-multiplier flags are true. Kernel reduction checks the equality independently
of the Python cache generator. -/
theorem cachedGramNumerator_eq_tt10 : ∀ i : Fin 64,
    cachedGramNumerator true true (640 + i) =
      gramNumerator true true (640 + i) := by
  decide +kernel

/-- The cached and directly evaluated integer Gram numerator intervals agree at lags 704 through
767 when both scaled-multiplier flags are true. -/
theorem cachedGramNumerator_eq_tt11 : ∀ i : Fin 64,
    cachedGramNumerator true true (704 + i) =
      gramNumerator true true (704 + i) := by
  decide +kernel

/-- The cached and directly evaluated integer Gram numerator intervals agree at lags 768 through
831 when both scaled-multiplier flags are true. The equality is verified by kernel reduction. -/
theorem cachedGramNumerator_eq_tt12 : ∀ i : Fin 64,
    cachedGramNumerator true true (768 + i) =
      gramNumerator true true (768 + i) := by
  decide +kernel

/-- The cached and directly evaluated integer Gram numerator intervals agree at lags 832 through
895 when both scaled-multiplier flags are true. Kernel reduction checks the equality independently
of the Python cache generator. -/
theorem cachedGramNumerator_eq_tt13 : ∀ i : Fin 64,
    cachedGramNumerator true true (832 + i) =
      gramNumerator true true (832 + i) := by
  decide +kernel

/-- The cached and directly evaluated integer Gram numerator intervals agree at lags 896 through
959 when both scaled-multiplier flags are true. Kernel reduction checks the equality independently
of the Python cache generator. -/
theorem cachedGramNumerator_eq_tt14 : ∀ i : Fin 64,
    cachedGramNumerator true true (896 + i) =
      gramNumerator true true (896 + i) := by
  decide +kernel

/-- The cached and directly evaluated integer Gram numerator intervals agree for the
scaled-multiplier pair at lags 960 through 1023. Kernel reduction checks the equality
independently of the Python cache generator. -/
theorem cachedGramNumerator_eq_tt15 : ∀ i : Fin 64,
    cachedGramNumerator true true (960 + i) =
      gramNumerator true true (960 + i) := by
  decide +kernel

end ConsensusADMM.RefinedEndpoint.Certificate

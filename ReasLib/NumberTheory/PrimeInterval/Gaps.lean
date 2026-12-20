/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.NumberTheory.ExplicitBounds.PrimeError

/-!
# Prime gaps and short intervals

A record gap controls earlier intervals. A pointwise error estimate at the two
endpoints gives the parallel criterion for intervals starting above a threshold.
-/

open Real Chebyshev Nat

def PrimeGap.IsRecord (p g : ℕ) : Prop :=
  ∃ n, nth_prime n = p ∧ nth_prime_gap n = g ∧
    ∀ k, nth_prime k < p → nth_prime_gap k < g

open Classical in
@[blueprint
  "first-gap-def"
  (title := "First prime gap")
  (statement := /--
  The value $P(g)$ is the first prime $p_n$ for which the prime gap
  $p_{n+1}-p_n$ is equal to $g$, or $0$ if no such gap
  exists. -/)]
noncomputable def PrimeGap.firstOccurrence (g : ℕ) : ℕ :=
  if h : ∃ n, nth_prime_gap n = g then
    nth_prime (Nat.find h)
  else 0

def PrimeGap.IsFirstRecord (g P : ℕ) : Prop :=
  PrimeGap.firstOccurrence g = P ∧
    ∀ g' ∈ Finset.Ico 1 g,
      Even g' ∨ g' = 1 → PrimeGap.firstOccurrence g' ∈ Set.Ico 1 P

attribute [blueprint
  "pi-inc"
  (title := "Increase in pi iff prime in short interval")
  (statement := /--
  There is a prime in $(x, x+h]$ iff $\pi(x+h) > \pi(x)$.
  -/)
  (proof := /-- Both are equivalent to $\sum_{x < p \leq x+h} 1 > 0$.-/)
  (latexEnv := "lemma")
  (discussion := 904)] HasPrimeInInterval.iff_pi_lt

attribute [blueprint
  "theta-inc"
  (title := "Increase in theta iff prime in short interval")
  (statement := /--
  There is a prime in $(x, x+h]$ iff $\theta(x+h) > \theta(x)$.
  -/)
  (proof := /-- Both are equivalent to $\sum_{x < p \leq x+h} \log p > 0$.-/)
  (latexEnv := "lemma")
  (discussion := 905)] HasPrimeInInterval.iff_theta_lt

@[blueprint
  "etheta-pi"
  (title := "Upper bound on Etheta implies prime in short interval")
  (statement := /--
  There is a prime in $(x, x+h]$ if $x E_\theta(x) + (x+h) E_\theta(x+h) < h$. -/)
  (proof := /-- Lower bound $\theta(x+h) - \theta(x)$ using
  $\theta(x+h) \geq x+h (1 - E_\theta(x+h))$ and $\theta(x) \leq x (1 + E_\theta(x))$
  and apply Lemma \ref{theta-inc}. -/)
  (latexEnv := "lemma")
  (discussion := 906)]
theorem HasPrimeInInterval.of_theta_error {x h : ℝ} (hx : 0 < x) (hh : 0 < h)
    (he : x * Eθ x + (x + h) * Eθ (x + h) < h) : HasPrimeInInterval x h := by
  rw [iff_theta_lt]
  unfold Eθ at he
  rw [mul_div_cancel₀ _ hx.ne', mul_div_cancel₀ _ (add_pos hx hh).ne'] at he
  linarith only [he, le_abs_self (θ x - x), neg_le_abs (θ (x + h) - (x + h))]

@[blueprint
  "etheta-num-pi"
  (title := "Numerical bound on Etheta implies prime in short interval")
  (statement := /--
  If $E_\theta(x) \leq \varepsilon(x_0)$ for all $x \geq x_0$, and
  $(2x+h) \varepsilon(x_0)  < h$, then there is a prime in $(x, x+h]$. -/)
  (proof := /-- Apply Lemma \ref{etheta-pi}. -/)
  (latexEnv := "lemma")
  (discussion := 907)]
theorem HasPrimeInInterval.of_numericalBound {x₀ x h ε : ℝ}
    (hθ : PrimeError.NumericalBound Eθ ε x₀) (hh : 0 < h) (hx₀ : x₀ ≤ x) (hx : 0 < x)
    (hε : (2 * x + h) * ε < h) : HasPrimeInInterval x h := by
  apply of_theta_error hx hh
  calc
    _ ≤ x * ε + (x + h) * ε :=
      add_le_add (mul_le_mul_of_nonneg_left (hθ x hx₀) hx.le)
        (mul_le_mul_of_nonneg_left (hθ _ (hx₀.trans (le_add_of_nonneg_right hh.le)))
          (add_pos hx hh).le)
    _ = (2 * x + h) * ε := by ring
    _ < h := hε

@[blueprint
  "etheta-classical-pi"
  (title := "Classical bound on Etheta implies prime in short interval")
  (statement := /--
  If $E_\theta(x)$ enjoys a classical bound for all $x \geq x_0$, $x \geq \exp( R (2B/C)^2 )$
  and $(2x+h) A \left(\frac{\log x}{R}\right)^B
  \exp\left(-C \left(\frac{\log x}{R}\right)^{1/2}\right) < h$,
  then there is a prime in $(x, x+h]$. -/)
  (proof := /-- Apply Lemma \ref{etheta-num-pi} and Lemma \ref{classical-to-numeric}. -/)
  (latexEnv := "lemma")
  (discussion := 909)]
theorem HasPrimeInInterval.of_classicalBound {x₀ x h A B C R : ℝ}
    (hθ : PrimeError.ClassicalBound Eθ A B C R x₀) (hA : 0 ≤ A) (hB : 0 < B)
    (hC : 0 < C) (hR : 0 < R) (hh : 0 < h) (hx : x₀ ≤ x)
    (hx' : exp (R * (2 * B / C) ^ 2) ≤ x)
    (hb : (2 * x + h) * PrimeError.admissible A B C R x < h) :
    HasPrimeInInterval x h :=
  of_numericalBound (hθ.numerical hA hB hC hR hx hx') hh le_rfl
    ((exp_pos _).trans_le hx') hb

@[blueprint
  "prime-gap-record-interval"
  (title := "Prime gap record implies prime in short interval")
  (statement := /--
  If there is a prime gap record $(g,p)$, then there is a prime in $(x,x+h]$
  whenever $2 \le x \le p$ and $h \geq g$. -/)
  (proof := /-- If $p_k$ is the largest prime less than or equal to $x$, then
  $p_{k+1} - p_k < g \leq h$, hence $x < p_{k+1} \leq x+h$, giving the claim. -/)
  (latexEnv := "lemma")
  (discussion := 908)]
theorem PrimeGap.IsRecord.hasPrimeInInterval {g p : ℕ} {x h : ℝ}
    (hgap : PrimeGap.IsRecord p g) (hx : x ≤ p) (hx_ge_two : x ≥ 2) (hh : h ≥ g) :
    HasPrimeInInterval x h := by
  obtain ⟨n, rfl, rfl, hrec⟩ := hgap
  obtain ⟨k, hl, hr⟩ := exists_nth_prime_le_lt hx_ge_two
  have hkn : nth_prime k ≤ nth_prime n := Nat.cast_le.mp (hl.trans hx)
  have hgap : nth_prime_gap k ≤ nth_prime_gap n := by
    rcases hkn.eq_or_lt with he | hlt
    · rw [(nth_strictMono infinite_setOfPred_prime).injective he]
    exact (hrec _ hlt).le
  apply (HasPrimeInInterval.iff_next_le hl hr).mpr
  have hle := (HasPrimeInInterval.iff_gap_le k h).mpr ((Nat.cast_le.mpr hgap).trans hh)
  exact ((HasPrimeInInterval.iff_next_le le_rfl (hl.trans_lt hr)).mp hle).trans
    (add_le_add_left hl _)

namespace PrimeGap

/-- Each record starts at the first occurrence of its length. -/
theorem IsRecord.firstOccurrence_eq {p g : ℕ} (h : IsRecord p g) : firstOccurrence g = p := by
  classical
  obtain ⟨n, rfl, hn, hrec⟩ := h
  have hex : ∃ k, nth_prime_gap k = g := ⟨n, hn⟩
  rw [firstOccurrence, dite_eq_left hex]
  have hmono := nth_strictMono infinite_setOfPred_prime
  exact le_antisymm (hmono.monotone (Nat.find_min' hex hn))
    (not_lt.mp fun hlt ↦ (hrec _ hlt).ne (Nat.find_spec hex))

/-- A first-occurrence record witnesses the smaller gaps before its prime. -/
theorem IsFirstRecord.exists_gap_before {g p : ℕ} (h : IsFirstRecord g p)
    {k : ℕ} (hk : k ∈ Finset.Ico 1 g) (hpar : Even k ∨ k = 1) :
    ∃ n, nth_prime_gap n = k ∧ nth_prime n < p := by
  classical
  have hpos := h.2 k hk hpar
  unfold firstOccurrence at hpos
  split at hpos
  · rename_i he
    exact ⟨Nat.find he, Nat.find_spec he, hpos.2⟩
  · exact absurd hpos.1 (by decide)

/-- eSHP Table 8. The first coordinate is the prime starting a record gap.
Using a row for a prime interval requires its `IsRecord` hypothesis. -/
def records : List (ℕ × ℕ) := [
  (2, 1), (3, 2), (7, 4), (23, 6), (89, 8), (113, 14),
  (523, 18), (887, 20), (1129, 22), (1327, 34), (155921, 86),
  (360653, 96), (370261, 112), (492113, 114), (1349533, 118),
  (1357201, 132), (2010733, 148), (4652353, 154),
  (17051707, 180), (20831323, 210), (47326693, 220),
  (122164747, 222), (189695659, 234), (191912783, 248),
  (387096133, 250), (436273009, 282), (1294268491, 288),
  (1453168141, 292), (2300942549, 320), (3842610773, 336),
  (4302407359, 354), (10726904659, 382), (20678048297, 384),
  (22367084959, 394), (25056082087, 456),
  (42652618343, 464), (127976334671, 468),
  (182226896239, 474), (241160624143, 486),
  (297501075799, 490), (303371455241, 500),
  (304599508537, 514), (416608695821, 516),
  (461690510011, 532), (614487453523, 534),
  (738832927927, 540), (1346294310749, 582),
  (1408695493609, 588), (1968188556461, 602),
  (2614941710599, 652), (7177162611713, 674),
  (13829048559701, 716), (19581334192423, 766),
  (1189459969825483, 916), (1686994940955803, 924),
  (1693182318746371, 1132),
  (43841547845541059, 1184),
  (55350776431903243, 1198),
  (80873624627234849, 1220),
  (203986478517455989, 1224),
  (218034721194214273, 1248),
  (305405826521087869, 1272),
  (352521223451364323, 1328),
  (401429925999153707, 1356),
  (418032645936712127, 1370),
  (804212830686677669, 1442),
  (1425172824437699411, 1476)
]

/-- eSHP Table 9. Each row lists a length and the first prime with that
gap. Its arithmetic assertion is `IsFirstRecord`. -/
def firstRecords : List (ℕ × ℕ) := [
  (1, 2), (2, 3), (4, 7), (6, 23), (8, 89), (10, 139),
  (12, 199), (16, 1831), (26, 2477), (28, 2971), (30, 4297),
  (32, 5591), (36, 9551), (38, 30593), (46, 81463),
  (56, 82073), (64, 89689), (66, 162143), (70, 173359),
  (74, 404597), (80, 542603), (88, 544279), (92, 927869),
  (94, 1100977), (102, 1444309), (108, 2238823),
  (116, 5845193), (124, 6752623), (134, 6958667),
  (140, 7621259), (142, 10343761), (144, 11981443),
  (150, 13626257), (156, 17983717), (158, 49269581),
  (166, 83751121), (186, 147684137), (194, 166726367),
  (200, 378043979), (224, 409866323), (226, 519653371),
  (228, 895858039), (254, 1202442089),
  (688, 110526670235599), (708, 143679495784681),
  (722, 218356872845927), (752, 255294593822687),
  (764, 323811481625339), (768, 423683030575549),
  (774, 469789142849483), (780, 471911699384963),
  (782, 726507223559111), (796, 1271309838631957),
  (812, 1710270958551941), (848, 2537070652896083),
  (866, 2759317684446707), (882, 3371055452381147),
  (886, 4127074165753081), (898, 4198168149492463),
  (922, 4286129201882221), (926, 6381944136489827),
  (928, 10244316228469423), (932, 10676480515967939),
  (968, 19124990244992669), (980, 19403684901755939),
  (986, 34847474118974633), (1006, 37343192296558573),
  (1018, 37967240836435909),
  (1040, 46246848392875127),
  (1048, 88089672331629091),
  (1052, 89219242873419107),
  (1066, 98436147540371287),
  (1094, 139033656446725643),
  (1114, 198887512806988729),
  (1124, 203153416523088323),
  (1144, 236552906662007587),
  (1150, 293464161465135373),
  (1172, 400240934741322419),
  (1186, 404444692323376357),
  (1192, 703390724952490921),
  (1202, 819615344996114321),
  (1208, 1331711247969025019),
  (1264, 1798556720194308703),
  (1290, 2980707563031238363),
  (1306, 3278018069102480227)
]

/-- The order and sizes of the two tables can be checked independently
of the arithmetic assertions about the rows. -/
theorem records_ordered :
    records.length = 67 ∧ firstRecords.length = 85 ∧
      records.Pairwise (fun a b ↦ a.1 < b.1 ∧ a.2 < b.2) ∧
      firstRecords.Pairwise (fun a b ↦ a.1 < b.1 ∧ a.2 < b.2) := by
  decide +kernel

end PrimeGap

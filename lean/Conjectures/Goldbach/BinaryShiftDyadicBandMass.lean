import Mathlib

/-!
# Auxiliary lemmas toward `L-goldbach-binary-shift-dyadic-band-mass` (WIP)

Working file (not a proof of the frozen target). It collects bookkeeping
lemmas that any eventual proof of the frozen statement needs:

* the weight `w`, the central weighted pair mass `R`, the shift band `I`;
* nonnegativity and a crude upper bound for `R`, a single-pair lower bound;
* a conditional reduction: a positive major main term plus an average error
  bound for the error over the shift band implies the frozen shape;
* positivity and a uniform lower bound for the truncated Goldbach singular
  series local factors.

The frozen target itself is an open conjecture and is not stated here.
-/

open Finset
open scoped BigOperators

namespace Conjectures.Goldbach.BinaryShiftDyadicBandMassAux

noncomputable section

/-- Prime weight: `log p` on primes, `0` elsewhere. -/
noncomputable def w (p : ℕ) : ℝ := if Nat.Prime p then Real.log (p : ℝ) else 0

/-- Central weighted prime-pair mass of `m`. -/
noncomputable def R (m : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (m + 1)).filter (fun p => m ≤ 3 * p ∧ 3 * p ≤ 2 * m),
    w p * w (m - p)

/-- The shift band `I = [k/4 + 1, k/2]`. -/
def shiftBand (k : ℕ) : Finset ℕ := Finset.Icc (k / 4 + 1) (k / 2)

lemma w_nonneg (p : ℕ) : 0 ≤ w p := by
  unfold w
  split_ifs with hp
  · exact Real.log_nonneg (by exact_mod_cast (le_of_lt hp.one_lt))
  · exact le_refl 0

lemma w_eq_zero_of_not_prime {p : ℕ} (hp : ¬ Nat.Prime p) : w p = 0 := by
  unfold w
  simp [hp]

/-- `w p` is bounded by `log (m+1)` as soon as `p ≤ m`. -/
lemma w_le_log_succ {p m : ℕ} (hpm : p ≤ m) : w p ≤ Real.log ((m : ℝ) + 1) := by
  by_cases hp : Nat.Prime p
  · have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hcast : (p : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hpm
    have h := Real.log_le_log hp_pos hcast
    unfold w
    simpa [hp] using h
  · rw [w_eq_zero_of_not_prime hp]
    apply Real.log_nonneg
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith

lemma R_nonneg (m : ℕ) : 0 ≤ R m := by
  unfold R
  exact Finset.sum_nonneg fun p _ => mul_nonneg (w_nonneg p) (w_nonneg (m - p))

lemma R_le (m : ℕ) : R m ≤ ((m : ℝ) + 1) * (Real.log ((m : ℝ) + 1)) ^ 2 := by
  unfold R
  set s := (Finset.range (m + 1)).filter (fun p => m ≤ 3 * p ∧ 3 * p ≤ 2 * m) with hs
  have hnon : 0 ≤ Real.log ((m : ℝ) + 1) := by
    apply Real.log_nonneg
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hterm : ∀ p ∈ s, w p * w (m - p) ≤ (Real.log ((m : ℝ) + 1)) ^ 2 := by
    intro p hps
    have hpm : p ≤ m := by
      have hmem := hps
      rw [hs] at hmem
      simp only [Finset.mem_filter, Finset.mem_range] at hmem
      omega
    have h1 : w p ≤ Real.log ((m : ℝ) + 1) := w_le_log_succ hpm
    have h2 : w (m - p) ≤ Real.log ((m : ℝ) + 1) := w_le_log_succ (Nat.sub_le m p)
    calc w p * w (m - p) ≤ Real.log ((m : ℝ) + 1) * Real.log ((m : ℝ) + 1) :=
          mul_le_mul h1 h2 (w_nonneg (m - p)) hnon
      _ = (Real.log ((m : ℝ) + 1)) ^ 2 := by ring
  calc ∑ p ∈ s, w p * w (m - p) ≤ ∑ _p ∈ s, (Real.log ((m : ℝ) + 1)) ^ 2 :=
        Finset.sum_le_sum hterm
    _ = (s.card : ℝ) * (Real.log ((m : ℝ) + 1)) ^ 2 := by
        simp [Finset.sum_const, mul_comm]
    _ ≤ ((m : ℝ) + 1) * (Real.log ((m : ℝ) + 1)) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have hcle := Finset.card_filter_le (Finset.range (m + 1))
          (fun p => m ≤ 3 * p ∧ 3 * p ≤ 2 * m)
        have hcard : s.card ≤ m + 1 := by
          have : s.card ≤ (Finset.range (m + 1)).card := hcle
          simpa [hs] using this
        exact_mod_cast hcard

/-- Single-pair lower bound: a central prime pair contributes its weight. -/
lemma R_ge_of_pair {m p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hm : p + q = m)
    (hlow : m ≤ 3 * p) (hhigh : 3 * p ≤ 2 * m) :
    Real.log (p : ℝ) * Real.log (q : ℝ) ≤ R m := by
  have hp_mem : p ∈ (Finset.range (m + 1)).filter (fun p => m ≤ 3 * p ∧ 3 * p ≤ 2 * m) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hsingle : w p * w (m - p) ≤ R m := by
    unfold R
    exact Finset.single_le_sum (f := fun p => w p * w (m - p))
      (fun p _ => mul_nonneg (w_nonneg p) (w_nonneg (m - p))) hp_mem
  have hsub : m - p = q := by omega
  rw [hsub] at hsingle
  unfold w at hsingle
  simpa [hp, hq] using hsingle

/-- The shift band is nonempty for `k ≥ 8`. -/
lemma shiftBand_nonempty {k : ℕ} (hk : 8 ≤ k) : (shiftBand k).Nonempty := by
  unfold shiftBand
  refine ⟨k / 4 + 1, ?_⟩
  simp only [Finset.mem_Icc]
  constructor
  · exact le_rfl
  · omega

lemma shiftBand_card_pos {k : ℕ} (hk : 8 ≤ k) : 0 < (shiftBand k).card :=
  Finset.card_pos.mpr (shiftBand_nonempty hk)

/-- **Conditional reduction.** If a major main term `M k e` is uniformly large
on the shift band, and the total error `R (2^k - 2^e) - M k e` is controlled in
absolute value by half of that main term, the frozen shape follows. -/
lemma target_of_main_and_error
    (M : ℕ → ℝ) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hmain : ∀ᶠ k in Filter.atTop,
      c₀ * ((shiftBand k).card : ℝ) * (2 : ℝ) ^ k
        ≤ ∑ e ∈ shiftBand k, M (2 ^ k - 2 ^ e))
    (herr : ∀ᶠ k in Filter.atTop,
      |∑ e ∈ shiftBand k, (R (2 ^ k - 2 ^ e) - M (2 ^ k - 2 ^ e))|
        ≤ (c₀ / 2) * ((shiftBand k).card : ℝ) * (2 : ℝ) ^ k) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ k ≥ K,
      c * ((shiftBand k).card : ℝ) * (2 : ℝ) ^ k
        ≤ ∑ e ∈ shiftBand k, R (2 ^ k - 2 ^ e) := by
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp hmain
  obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp herr
  refine ⟨c₀ / 2, half_pos hc₀, max K₁ K₂, ?_⟩
  intro k hk
  have hk₁ : K₁ ≤ k := le_trans (le_max_left _ _) hk
  have hk₂ : K₂ ≤ k := le_trans (le_max_right _ _) hk
  have hA := hK₁ k hk₁
  have hB := hK₂ k hk₂
  have hsplit : ∑ e ∈ shiftBand k, R (2 ^ k - 2 ^ e)
      = (∑ e ∈ shiftBand k, M (2 ^ k - 2 ^ e))
        + ∑ e ∈ shiftBand k, (R (2 ^ k - 2 ^ e) - M (2 ^ k - 2 ^ e)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hB' : -(c₀ / 2 * ((shiftBand k).card : ℝ) * (2 : ℝ) ^ k)
      ≤ ∑ e ∈ shiftBand k, (R (2 ^ k - 2 ^ e) - M (2 ^ k - 2 ^ e)) := (abs_le.mp hB).1
  have hsum : (c₀ / 2) * ((shiftBand k).card : ℝ) * (2 : ℝ) ^ k
      ≤ ∑ e ∈ shiftBand k, R (2 ^ k - 2 ^ e) := by
    rw [hsplit]
    linarith
  exact hsum

/-! ### Finite Goldbach singular-series local factors -/

/-- Local factor of the Goldbach singular series at an odd prime `p`,
depending on whether `p` divides the even target `m`. -/
noncomputable def localFactor (m p : ℕ) : ℝ :=
  if p ∣ m then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1 - 1 / ((p : ℝ) - 1) ^ 2

/-- Finite truncation of the Goldbach singular series at odd primes `≤ z`,
with the standard factor `2` for the prime `2`. -/
noncomputable def singSeries (m z : ℕ) : ℝ :=
  2 * ∏ p ∈ (Finset.Icc 3 z).filter Nat.Prime, localFactor m p

lemma localFactor_pos {m p : ℕ} (hp : Nat.Prime p) (h3 : 3 ≤ p) : 0 < localFactor m p := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h3
  have hbase : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  unfold localFactor
  split_ifs with _hdvd
  · have hden : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    have hnum : (0 : ℝ) < (p : ℝ) - 1 := hbase
    exact div_pos hnum hden
  · have hsq : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := pow_pos hbase 2
    have hone : (1 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
    exact sub_pos.mpr ((div_lt_one hsq).mpr hone)

lemma localFactor_ge_coprime {m p : ℕ} (hp : Nat.Prime p) (h3 : 3 ≤ p) :
    1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ localFactor m p := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h3
  have hbase : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  unfold localFactor
  split_ifs with _hdvd
  · have hden : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    have hge1 : (1 : ℝ) ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      rw [le_div_iff₀ hden]
      linarith
    have hsub : 1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ (1 : ℝ) := by
      have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
      linarith
    linarith
  · exact le_rfl

lemma singSeries_pos {m z : ℕ} : 0 < singSeries m z := by
  unfold singSeries
  apply mul_pos (by norm_num)
  apply Finset.prod_pos
  intro p hp
  have hmem := Finset.mem_filter.mp hp
  exact localFactor_pos hmem.2 (Finset.mem_Icc.mp hmem.1).1

/-- The `p ∤ m` local factor. -/
noncomputable def coprimeFactor (p : ℕ) : ℝ := 1 - 1 / ((p : ℝ) - 1) ^ 2

lemma coprimeFactor_nonneg {p : ℕ} (h3 : 3 ≤ p) : 0 ≤ coprimeFactor p := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h3
  have hbase : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hsq : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := pow_pos hbase 2
  unfold coprimeFactor
  rw [sub_nonneg, div_le_one hsq]
  nlinarith

/-- Uniform lower bound for the truncated singular series: replace every
local factor by its `p ∤ m` value. -/
lemma singSeries_lower (m z : ℕ) :
    2 * ∏ p ∈ (Finset.Icc 3 z).filter Nat.Prime, coprimeFactor p
      ≤ singSeries m z := by
  unfold singSeries
  have key : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ 3 ≤ p) →
      (∏ p ∈ s, coprimeFactor p) ≤ ∏ p ∈ s, localFactor m p := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha' : Nat.Prime a ∧ 3 ≤ a := hs a (Finset.mem_insert_self a s)
      have hs' : ∀ p ∈ s, Nat.Prime p ∧ 3 ≤ p :=
        fun p hp => hs p (Finset.mem_insert_of_mem hp)
      have hle : coprimeFactor a ≤ localFactor m a :=
        localFactor_ge_coprime ha'.1 ha'.2
      have hfa : 0 ≤ coprimeFactor a := coprimeFactor_nonneg ha'.2
      have hprod_nonneg : 0 ≤ ∏ p ∈ s, coprimeFactor p :=
        Finset.prod_nonneg fun p hp => coprimeFactor_nonneg (hs' p hp).2
      have hprod_le : (∏ p ∈ s, coprimeFactor p) ≤ ∏ p ∈ s, localFactor m p := ih hs'
      have hloc_nonneg : 0 ≤ localFactor m a := le_trans hfa hle
      exact mul_le_mul hle hprod_le hprod_nonneg hloc_nonneg
  have hfit : ∀ p ∈ (Finset.Icc 3 z).filter Nat.Prime, Nat.Prime p ∧ 3 ≤ p := by
    intro p hp
    have hmem := Finset.mem_filter.mp hp
    exact ⟨hmem.2, (Finset.mem_Icc.mp hmem.1).1⟩
  have hprod := key ((Finset.Icc 3 z).filter Nat.Prime) hfit
  nlinarith [hprod]

/-! ### The model main term and its uniform lower bound -/

/-- Model main term for the central pair mass of `m`, using the truncated
singular series at the prime `3` and the central interval length `m/3`. -/
noncomputable def mainTerm (m : ℕ) : ℝ := singSeries m 3 * (m : ℝ) / 3

lemma singSeries_three_eq (m : ℕ) : singSeries m 3 = 2 * localFactor m 3 := by
  unfold singSeries
  have hfilter : (Finset.Icc 3 3).filter Nat.Prime = {3} := by decide
  rw [hfilter, Finset.prod_singleton]

lemma localFactor_three_ge (m : ℕ) : (3 : ℝ) / 4 ≤ localFactor m 3 := by
  have h := localFactor_ge_coprime (m := m) (p := 3) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

lemma singSeries_three_ge (m : ℕ) : (3 : ℝ) / 2 ≤ singSeries m 3 := by
  rw [singSeries_three_eq]
  linarith [localFactor_three_ge m]

lemma mainTerm_nonneg (m : ℕ) : 0 ≤ mainTerm m := by
  unfold mainTerm
  have h := singSeries_pos (m := m) (z := 3)
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  positivity

/-- The model main term is uniformly comparable to `m/2`. -/
lemma mainTerm_ge_half (m : ℕ) : (m : ℝ) / 2 ≤ mainTerm m := by
  unfold mainTerm
  have h := singSeries_three_ge m
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  nlinarith

/-- Cast of the shifted target. -/
lemma cast_shift {e k : ℕ} (he : e ≤ k) :
    ((2 ^ k - 2 ^ e : ℕ) : ℝ) = (2 : ℝ) ^ k - (2 : ℝ) ^ e := by
  rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) he)]
  push_cast
  ring

/-- **Main-term lower bound.** For `k ≥ 8`, the sum of the model main terms
over the shift band is already at least `(1/4)·|I|·2^k`. -/
lemma mainTerm_sum_lower (k : ℕ) (hk : 8 ≤ k) :
    (1 / 4 : ℝ) * ((shiftBand k).card : ℝ) * (2 : ℝ) ^ k
      ≤ ∑ e ∈ shiftBand k, mainTerm (2 ^ k - 2 ^ e) := by
  have hk2 : 2 ≤ k := by omega
  have hterm : ∀ e ∈ shiftBand k, (2 : ℝ) ^ k / 4 ≤ mainTerm (2 ^ k - 2 ^ e) := by
    intro e he
    have hek : e ≤ k := by
      have hmem := Finset.mem_Icc.mp he
      have h1 : e ≤ k / 2 := hmem.2
      have h2 : k / 2 ≤ k := Nat.div_le_self k 2
      exact le_trans h1 h2
    have hcast := cast_shift hek
    have hme : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ k / 2 := by
      have hmem := Finset.mem_Icc.mp he
      have hhalf : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (k / 2) := by
        apply pow_le_pow_right₀ (by norm_num)
        exact hmem.2
      have hkpow : (2 : ℝ) ^ (k / 2) ≤ (2 : ℝ) ^ k / 2 := by
        have hexp : k / 2 + 1 ≤ k := by omega
        have hh : (2 : ℝ) ^ (k / 2 + 1) ≤ (2 : ℝ) ^ k := by
          apply pow_le_pow_right₀ (by norm_num) hexp
        have : (2 : ℝ) ^ (k / 2 + 1) = 2 * (2 : ℝ) ^ (k / 2) := by rw [pow_succ]; ring
        rw [this] at hh
        linarith
      linarith
    have htwo : (2 : ℝ) ^ k - (2 : ℝ) ^ e ≥ (2 : ℝ) ^ k / 2 := by linarith
    have hhalf := mainTerm_ge_half (2 ^ k - 2 ^ e)
    rw [hcast] at hhalf
    linarith
  have hsum : (∑ e ∈ shiftBand k, ((2 : ℝ) ^ k / 4))
      ≤ ∑ e ∈ shiftBand k, mainTerm (2 ^ k - 2 ^ e) :=
    Finset.sum_le_sum hterm
  have hconst : (∑ _e ∈ shiftBand k, (2 : ℝ) ^ k / 4)
      = ((shiftBand k).card : ℝ) * ((2 : ℝ) ^ k / 4) := by
    simp [Finset.sum_const, mul_comm]
  rw [hconst] at hsum
  nlinarith

lemma mainTerm_sum_lower_eventually :
    ∀ᶠ k in Filter.atTop,
      (1 / 4 : ℝ) * ((shiftBand k).card : ℝ) * (2 : ℝ) ^ k
        ≤ ∑ e ∈ shiftBand k, mainTerm (2 ^ k - 2 ^ e) := by
  filter_upwards [Filter.eventually_ge_atTop 8] with k hk
  exact mainTerm_sum_lower k hk

/-- **Reduced target.** The frozen shape follows from the average error bound
`|∑_e (R(2^k-2^e) - mainTerm(2^k-2^e))| ≤ (1/8)·|I|·2^k`. -/
lemma target_of_error_bound
    (herr : ∀ᶠ k in Filter.atTop,
      |∑ e ∈ shiftBand k, (R (2 ^ k - 2 ^ e) - mainTerm (2 ^ k - 2 ^ e))|
        ≤ (1 / 8) * ((shiftBand k).card : ℝ) * (2 : ℝ) ^ k) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ k ≥ K,
      c * ((shiftBand k).card : ℝ) * (2 : ℝ) ^ k
        ≤ ∑ e ∈ shiftBand k, R (2 ^ k - 2 ^ e) := by
  refine target_of_main_and_error mainTerm (1 / 4) (by norm_num)
    mainTerm_sum_lower_eventually ?_
  have hconst : (1 / 8 : ℝ) = (1 / 4 : ℝ) / 2 := by norm_num
  simpa [hconst] using herr

/-! ### Error decomposition over the shift band -/

/-- Signed error of the model main term on the shift band. -/
noncomputable def errSum (k : ℕ) : ℝ :=
  ∑ e ∈ shiftBand k, (R (2 ^ k - 2 ^ e) - mainTerm (2 ^ k - 2 ^ e))

/-- Negative part of the error sum. -/
noncomputable def negErr (k : ℕ) : ℝ := max 0 (-(errSum k))

lemma errSum_eq (k : ℕ) :
    errSum k = (∑ e ∈ shiftBand k, R (2 ^ k - 2 ^ e))
      - ∑ e ∈ shiftBand k, mainTerm (2 ^ k - 2 ^ e) := by
  unfold errSum
  rw [Finset.sum_sub_distrib]

lemma sum_R_eq_main_add_errSum (k : ℕ) :
    (∑ e ∈ shiftBand k, R (2 ^ k - 2 ^ e))
      = (∑ e ∈ shiftBand k, mainTerm (2 ^ k - 2 ^ e)) + errSum k := by
  unfold errSum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => by ring

lemma negErr_nonneg (k : ℕ) : 0 ≤ negErr k := le_max_left 0 _

lemma neg_err_le_negErr (k : ℕ) : -(errSum k) ≤ negErr k := le_max_right 0 _

lemma negErr_eq_zero_of_nonneg {k : ℕ} (h : 0 ≤ errSum k) : negErr k = 0 := by
  unfold negErr
  rw [max_eq_left]
  linarith

/-- **One-sided reduction.** It suffices that the *negative part* of the signed
error sum is at most `(1/8)·|I|·2^k`; no upper bound on the positive part is
needed. -/
lemma target_of_negErr_bound
    (h : ∀ᶠ k in Filter.atTop,
      negErr k ≤ (1 / 8 : ℝ) * ((shiftBand k).card : ℝ) * (2 : ℝ) ^ k) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ k ≥ K,
      c * ((shiftBand k).card : ℝ) * (2 : ℝ) ^ k
        ≤ ∑ e ∈ shiftBand k, R (2 ^ k - 2 ^ e) := by
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp h
  refine ⟨1 / 8, by norm_num, max 8 K₀, ?_⟩
  intro k hk
  have hk8 : 8 ≤ k := le_trans (le_max_left _ _) hk
  have hkK : K₀ ≤ k := le_trans (le_max_right _ _) hk
  have hmain := mainTerm_sum_lower k hk8
  have hbound := hK₀ k hkK
  have hneg : -(errSum k) ≤ (1 / 8 : ℝ) * ((shiftBand k).card : ℝ) * (2 : ℝ) ^ k :=
    le_trans (neg_err_le_negErr k) hbound
  have hsum := sum_R_eq_main_add_errSum k
  nlinarith

/-- Consequence of `target_of_negErr_bound`: a nonnegative error sum for all
large `k` implies the frozen shape. -/
lemma target_of_errSum_nonneg
    (h : ∀ᶠ k in Filter.atTop, 0 ≤ errSum k) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ k ≥ K,
      c * ((shiftBand k).card : ℝ) * (2 : ℝ) ^ k
        ≤ ∑ e ∈ shiftBand k, R (2 ^ k - 2 ^ e) := by
  refine target_of_negErr_bound ?_
  filter_upwards [h] with k hk
  rw [negErr_eq_zero_of_nonneg hk]
  positivity

/-! ### Per-shift defect interfaces -/

/-- The model main term in the simplified local-factor form used by the cut
proposal: `main(m) = if 3 ∣ m then 4m/3 else m/2`. -/
lemma mainTerm_eq_main (m : ℕ) :
    mainTerm m = (if 3 ∣ m then (4 : ℝ) * (m : ℝ) / 3 else (m : ℝ) / 2) := by
  unfold mainTerm
  rw [singSeries_three_eq]
  unfold localFactor
  split_ifs with h
  · norm_num
  · norm_num
    ring

/-- Per-shift defect: how much the model main term exceeds the true mass. -/
noncomputable def defect (k e : ℕ) : ℝ :=
  mainTerm (2 ^ k - 2 ^ e) - R (2 ^ k - 2 ^ e)

/-- Total positive defect over the shift band. -/
noncomputable def defectSum (k : ℕ) : ℝ :=
  ∑ e ∈ shiftBand k, max 0 (defect k e)

lemma defectSum_nonneg (k : ℕ) : 0 ≤ defectSum k :=
  Finset.sum_nonneg fun e _ => le_max_left 0 _

lemma negErr_le_defectSum (k : ℕ) : negErr k ≤ defectSum k := by
  unfold negErr errSum defectSum
  have hflip : -(∑ e ∈ shiftBand k, (R (2 ^ k - 2 ^ e) - mainTerm (2 ^ k - 2 ^ e)))
      = ∑ e ∈ shiftBand k, (mainTerm (2 ^ k - 2 ^ e) - R (2 ^ k - 2 ^ e)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [hflip]
  have hmax : max 0 (∑ e ∈ shiftBand k, (mainTerm (2 ^ k - 2 ^ e) - R (2 ^ k - 2 ^ e)))
      ≤ ∑ e ∈ shiftBand k, max 0 (mainTerm (2 ^ k - 2 ^ e) - R (2 ^ k - 2 ^ e)) := by
    apply max_le
    · apply Finset.sum_nonneg
      intro e _
      exact le_max_left 0 _
    · apply Finset.sum_le_sum
      intro e _
      exact le_max_right 0 _
  simpa [defect] using hmax

/-- **Defect-sum reduction.** It suffices that the total positive defect over
the band is at most `(1/8)·|I|·2^k`. -/
lemma target_of_defectSum_bound
    (h : ∀ᶠ k in Filter.atTop,
      defectSum k ≤ (1 / 8 : ℝ) * ((shiftBand k).card : ℝ) * (2 : ℝ) ^ k) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ k ≥ K,
      c * ((shiftBand k).card : ℝ) * (2 : ℝ) ^ k
        ≤ ∑ e ∈ shiftBand k, R (2 ^ k - 2 ^ e) := by
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp h
  refine ⟨1 / 8, by norm_num, max 8 K₀, ?_⟩
  intro k hk
  have hk8 : 8 ≤ k := le_trans (le_max_left _ _) hk
  have hkK : K₀ ≤ k := le_trans (le_max_right _ _) hk
  have hmain := mainTerm_sum_lower k hk8
  have hbound := hK₀ k hkK
  have hneg : -(errSum k) ≤ (1 / 8 : ℝ) * ((shiftBand k).card : ℝ) * (2 : ℝ) ^ k :=
    le_trans (neg_err_le_negErr k) (le_trans (negErr_le_defectSum k) hbound)
  have hsum := sum_R_eq_main_add_errSum k
  nlinarith

/-- **Pointwise reduction.** It suffices to bound every single per-shift defect
by `(1/8)·2^k` (a stronger but clean analytic target). -/
lemma target_of_pointwise_defect
    (h : ∀ᶠ k in Filter.atTop,
      ∀ e ∈ shiftBand k, defect k e ≤ (1 / 8 : ℝ) * (2 : ℝ) ^ k) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ k ≥ K,
      c * ((shiftBand k).card : ℝ) * (2 : ℝ) ^ k
        ≤ ∑ e ∈ shiftBand k, R (2 ^ k - 2 ^ e) := by
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp h
  refine ⟨1 / 8, by norm_num, max 8 K₀, ?_⟩
  intro k hk
  have hk8 : 8 ≤ k := le_trans (le_max_left _ _) hk
  have hkK : K₀ ≤ k := le_trans (le_max_right _ _) hk
  have hmain := mainTerm_sum_lower k hk8
  have hterm : ∀ e ∈ shiftBand k, defect k e ≤ (1 / 8 : ℝ) * (2 : ℝ) ^ k := hK₀ k hkK
  have hsum_defect : (∑ e ∈ shiftBand k, defect k e)
      ≤ ((shiftBand k).card : ℝ) * ((1 / 8 : ℝ) * (2 : ℝ) ^ k) := by
    calc ∑ e ∈ shiftBand k, defect k e
        ≤ ∑ _e ∈ shiftBand k, (1 / 8 : ℝ) * (2 : ℝ) ^ k := Finset.sum_le_sum hterm
      _ = ((shiftBand k).card : ℝ) * ((1 / 8 : ℝ) * (2 : ℝ) ^ k) := by
          simp [Finset.sum_const, mul_comm]
  have hdefeq : (∑ e ∈ shiftBand k, defect k e)
      = (∑ e ∈ shiftBand k, mainTerm (2 ^ k - 2 ^ e))
        - ∑ e ∈ shiftBand k, R (2 ^ k - 2 ^ e) := by
    unfold defect
    rw [Finset.sum_sub_distrib]
  nlinarith

end

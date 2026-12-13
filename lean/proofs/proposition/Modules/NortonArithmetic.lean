import Mathlib

open scoped BigOperators

noncomputable def primeAt (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

noncomputable def productFrom (n length : ℕ) : ℚ :=
  ∏ i ∈ Finset.range length, (primeAt (n + i) : ℚ) / ((primeAt (n + i) : ℚ) - 1)

def threshold (n length : ℕ) : Prop :=
  0 < length ∧ productFrom n (length - 1) < 2 ∧ 2 < productFrom n length

theorem primeAt_isPrime (n : ℕ) : Nat.Prime (primeAt n) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

theorem productFrom_succ (n k : ℕ) :
    productFrom n (k + 1) = productFrom n k *
      ((primeAt (n + k) : ℚ) / (primeAt (n + k) - 1)) := by
  unfold productFrom
  rw [Finset.prod_range_succ]

theorem productFrom_pos (n k : ℕ) : 0 < productFrom n k := by
  unfold productFrom
  apply Finset.prod_pos
  intro j _
  have hp : (2 : ℚ) ≤ primeAt (n + j) := by exact_mod_cast (primeAt_isPrime (n + j)).two_le
  exact div_pos (by linarith) (by linarith)

theorem productFrom_strictMono (n : ℕ) : StrictMono (productFrom n) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [productFrom_succ]
  have hp : (2 : ℚ) ≤ primeAt (n + k) := by exact_mod_cast (primeAt_isPrime (n + k)).two_le
  have hratio : (1 : ℚ) < (primeAt (n + k) : ℚ) / (primeAt (n + k) - 1) :=
    (lt_div_iff₀ (by linarith)).mpr (by linarith)
  simpa using mul_lt_mul_of_pos_left hratio (productFrom_pos n k)

theorem threshold_sInf {n k : ℕ} (hk : threshold n k) :
    sInf {length : ℕ | threshold n length} = k := by
  refine le_antisymm (Nat.sInf_le hk) ?_
  let m := sInf {length : ℕ | threshold n length}
  have hm := Nat.sInf_mem (s := {length : ℕ | threshold n length}) ⟨k, hk⟩
  change threshold n m at hm
  change k ≤ m
  by_contra! hmk
  have h := (productFrom_strictMono n).monotone (show m ≤ k - 1 by omega)
  exact (not_lt_of_ge (hm.2.2.le.trans h)) hk.2.1

theorem prime_segment {n k a b : ℕ} (hn : 0 < n)
    (ha : Nat.count Nat.Prime a = n - 1) (hb : Nat.count Nat.Prime b = n - 1 + k) :
    productFrom n k =
      ∏ p ∈ Finset.Ico a b, if p.Prime then (p : ℚ) / (p - 1) else 1 := by
  classical
  unfold productFrom
  rw [← Finset.prod_filter]
  refine Finset.prod_bij (fun j _ => primeAt (n + j)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    change Nat.nth Nat.Prime (n + j - 1) ∈ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
      ⟨(Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp (by rw [ha]; omega),
        (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mp (by rw [hb]; omega)⟩,
      (primeAt_isPrime (n + j))⟩
  · intro i _ j _ he
    have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective he
    omega
  · intro p hp
    have ⟨hrange, hprime⟩ := Finset.mem_filter.mp hp
    have hpcount : n - 1 ≤ Nat.count Nat.Prime p :=
      ha ▸ Nat.count_monotone Nat.Prime (Finset.mem_Ico.mp hrange).1
    have hpbound : Nat.count Nat.Prime p < n - 1 + k :=
      hb ▸ Nat.count_strict_mono hprime (Finset.mem_Ico.mp hrange).2
    refine ⟨Nat.count Nat.Prime p - (n - 1), Finset.mem_range.mpr (by omega), ?_⟩
    unfold primeAt
    rw [show n + (Nat.count Nat.Prime p - (n - 1)) - 1 = Nat.count Nat.Prime p by omega]
    exact Nat.nth_count hprime

def numeratorAt (p : ℕ) : ℕ := if p.Prime then p else 1
def denominatorAt (p : ℕ) : ℕ := if p.Prime then p - 1 else 1

theorem scaled_product (a b : ℕ) :
    (∏ p ∈ Finset.Ico a b, if p.Prime then (p : ℚ) / (p - 1) else 1) =
      ↑(∏ p ∈ Finset.Ico a b, numeratorAt p) / ↑(∏ p ∈ Finset.Ico a b, denominatorAt p) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p _
  by_cases h : p.Prime
  · simp [numeratorAt, denominatorAt, h, Nat.cast_sub h.one_lt.le]
  · simp [numeratorAt, denominatorAt, h]

theorem denominator_pos (a b : ℕ) :
    0 < ∏ p ∈ Finset.Ico a b, denominatorAt p := by
  apply Finset.prod_pos
  intro p _
  by_cases h : p.Prime
  · simp [denominatorAt, h, Nat.sub_pos_of_lt h.one_lt]
  · simp [denominatorAt, h]

def trialPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227]

def fastPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && !(trialPrimes.any fun p => decide (p * p ≤ n) && (n % p == 0))

theorem trialPrimes_complete (p : ℕ) (hp : p < 229) :
    p ∈ trialPrimes ↔ p.Prime := by
  interval_cases p <;> norm_num [trialPrimes]

theorem fastPrime_correct {n : ℕ} (hn : n < 229 ^ 2) :
    fastPrime n = true ↔ n.Prime := by
  unfold fastPrime
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  rw [List.any_eq_false]
  constructor
  · rintro ⟨h2, hnot⟩
    by_contra hnp
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hsmall : n.minFac < 229 := by nlinarith
    have hmem := (trialPrimes_complete _ hsmall).mpr (Nat.minFac_prime (by omega))
    have hbad := hnot _ hmem
    have hle : n.minFac * n.minFac ≤ n := by simpa [pow_two] using hs
    have hm : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
    simp [hle, hm] at hbad
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro p hmem
    by_cases hle : p * p ≤ n
    · have hlt : p < 229 := by nlinarith
      have hprime := (trialPrimes_complete _ hlt).mp hmem
      have hpn : p < n := by nlinarith [hprime.two_le]
      have hmod : n % p ≠ 0 := fun he =>
        (hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero he)).elim
          (fun h => (Nat.ne_of_gt hprime.one_lt) h) (fun h => (Nat.ne_of_lt hpn) h)
      simp [hle, hmod]
    · simp [hle]


theorem countFast (n : ℕ) (hn : n ≤ 229 ^ 2) :
    Nat.count Nat.Prime n = Nat.count (fun p => fastPrime p = true) n := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro p hp
  exact (fastPrime_correct ((Finset.mem_range.mp hp).trans_le hn)).symm

def fastNumerator (p : ℕ) : ℕ := if fastPrime p then p else 1
def fastDenominator (p : ℕ) : ℕ := if fastPrime p then p - 1 else 1

theorem numerator_fast (a b : ℕ) (hb : b ≤ 229 ^ 2) :
    (∏ p ∈ Finset.Ico a b, numeratorAt p) = ∏ p ∈ Finset.Ico a b, fastNumerator p := by
  apply Finset.prod_congr rfl
  intro p hp
  simp only [numeratorAt, fastNumerator,
    fastPrime_correct ((Finset.mem_Ico.mp hp).2.trans_le hb)]

theorem denominator_fast (a b : ℕ) (hb : b ≤ 229 ^ 2) :
    (∏ p ∈ Finset.Ico a b, denominatorAt p) = ∏ p ∈ Finset.Ico a b, fastDenominator p := by
  apply Finset.prod_congr rfl
  intro p hp
  simp only [denominatorAt, fastDenominator,
    fastPrime_correct ((Finset.mem_Ico.mp hp).2.trans_le hb)]

theorem interval_step {a b c : ℕ} {u v : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c)
    (f : ℕ → ℕ)
    (hl : (∏ p ∈ Finset.Ico a b, f p) = u)
    (hr : (∏ p ∈ Finset.Ico b c, f p) = v) :
    (∏ p ∈ Finset.Ico a c, f p) = u * v := by
  rw [← Finset.prod_Ico_consecutive f hab hbc, hl, hr]

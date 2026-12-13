import Target
import NortonChecks

private theorem identified_prime (n p : ℕ) (hcount : Nat.count Nat.Prime p = n - 1)
    (hp : p.Prime) : primeAt n = p := by
  unfold primeAt
  rw [← hcount]
  exact Nat.nth_count hp

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  let a : ℕ → ℕ := fun n => sInf {k : ℕ | threshold n k}
  have h46 : a 46 = 4775 :=
    threshold_sInf ⟨by decide, product_check_46_4774, product_check_46_4775⟩
  have h47 : a 47 = 5016 :=
    threshold_sInf ⟨by decide, product_check_47_5015, product_check_47_5016⟩
  have h48 : a 48 = 5255 :=
    threshold_sInf ⟨by decide, product_check_48_5254, product_check_48_5255⟩
  have hdiff : (a 48 : ℤ) + (a 46 : ℤ) - 2 * (a 47 : ℤ) < 0 := by
    rw [h46, h47, h48]
    decide
  have hg : primeAt 31 - primeAt 30 < primeAt 47 - primeAt 46 :=
    h 47 (by decide) hdiff 31 (by decide) (by decide)
  rw [identified_prime 31 127 prime_count_127 (by norm_num),
    identified_prime 30 113 prime_count_113 (by norm_num),
    identified_prime 47 211 prime_count_211 (by norm_num),
    identified_prime 46 199 prime_count_199 (by norm_num)] at hg
  exact (by decide : ¬ (127 - 113 : ℕ) < 211 - 199) hg

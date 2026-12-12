import Mathlib

def wishpool_target_prop : Prop :=
  let primeAt : ℕ → ℕ := fun n => Nat.nth Nat.Prime (n - 1)
  let productFrom : ℕ → ℕ → ℚ := fun n length =>
    (Finset.range length).prod (fun offset =>
      (primeAt (n + offset) : ℚ) / ((primeAt (n + offset) : ℚ) - 1))
  let a : ℕ → ℕ := fun n =>
    sInf {length : ℕ | 0 < length ∧
      productFrom n (length - 1) < 2 ∧ 2 < productFrom n length}
  let secondDifference : ℕ → ℤ := fun n =>
    (a (n + 1) : ℤ) + (a (n - 1) : ℤ) - 2 * (a n : ℤ)
  let precedingGap : ℕ → ℕ := fun n => primeAt n - primeAt (n - 1)
  ∀ n : ℕ, 3 ≤ n → secondDifference n < 0 →
    ∀ m : ℕ, 2 ≤ m → m < n → precedingGap m < precedingGap n

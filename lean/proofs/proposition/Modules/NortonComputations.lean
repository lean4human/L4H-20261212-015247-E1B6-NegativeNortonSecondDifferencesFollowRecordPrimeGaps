import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Count

/-! Executable trial division and product factors for the finite certificates. -/

def trialPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227]

def fastPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && !(trialPrimes.any fun p => decide (p * p ≤ n) && (n % p == 0))

def fastNumerator (p : ℕ) : ℕ := if fastPrime p then p else 1
def fastDenominator (p : ℕ) : ℕ := if fastPrime p then p - 1 else 1

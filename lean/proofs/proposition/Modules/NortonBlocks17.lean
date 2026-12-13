import NortonArithmetic

open scoped BigOperators

theorem blockCount51430 : Nat.count (fun p => fastPrime (51430 + p) = true) 128 = 15 := by
  decide +kernel

theorem blockNum51430 : (∏ p ∈ Finset.Ico 51430 51558, fastNumerator p) = 47341592114985676908096663488888167960797517494171560503835843679894817 := by
  decide +kernel

theorem blockDen51430 : (∏ p ∈ Finset.Ico 51430 51558, fastDenominator p) = 47327801224046304190134601997530559908254366865244624407347855360000000 := by
  decide +kernel

theorem blockCount51558 : Nat.count (fun p => fastPrime (51558 + p) = true) 128 = 14 := by
  decide +kernel

theorem blockNum51558 : (∏ p ∈ Finset.Ico 51558 51686, fastNumerator p) = 954930846882744814824697268622138301266102909681127857207914255777 := by
  decide +kernel

theorem blockDen51558 : (∏ p ∈ Finset.Ico 51558 51686, fastDenominator p) = 954671912179396347276460858150699093658085744306583894412073369600 := by
  decide +kernel

theorem blockCount51686 : Nat.count (fun p => fastPrime (51686 + p) = true) 128 = 10 := by
  decide +kernel

theorem blockNum51686 : (∏ p ∈ Finset.Ico 51686 51814, fastNumerator p) = 137796030144871127556799253909849302207851259003 := by
  decide +kernel

theorem blockDen51686 : (∏ p ∈ Finset.Ico 51686 51814, fastDenominator p) = 137769406017468744856383873734382007976617574400 := by
  decide +kernel

theorem blockCount51814 : Nat.count (fun p => fastPrime (51814 + p) = true) 13 = 1 := by
  decide +kernel

theorem blockNum51814 : (∏ p ∈ Finset.Ico 51814 51827, fastNumerator p) = 51817 := by
  decide +kernel

theorem blockDen51814 : (∏ p ∈ Finset.Ico 51814 51827, fastDenominator p) = 51816 := by
  decide +kernel

theorem blockCount51827 : Nat.count (fun p => fastPrime (51827 + p) = true) 1 = 1 := by
  decide +kernel

theorem blockNum51827 : (∏ p ∈ Finset.Ico 51827 51828, fastNumerator p) = 51827 := by
  decide +kernel

theorem blockDen51827 : (∏ p ∈ Finset.Ico 51827 51828, fastDenominator p) = 51826 := by
  decide +kernel

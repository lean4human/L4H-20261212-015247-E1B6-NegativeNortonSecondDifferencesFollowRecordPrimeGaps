import NortonComputations

open scoped BigOperators

theorem blockCount0 : Nat.count (fun p => fastPrime (0 + p) = true) 113 = 29 := by
  decide +kernel

theorem blockNum0 : (∏ p ∈ Finset.Ico 0 113, fastNumerator p) = 279734996817854936178276161872067809674997230 := by
  decide +kernel

theorem blockDen0 : (∏ p ∈ Finset.Ico 0 113, fastDenominator p) = 32391850891370776476185030958923120640000000 := by
  decide +kernel

theorem blockCount113 : Nat.count (fun p => fastPrime (113 + p) = true) 14 = 1 := by
  decide +kernel

theorem blockNum113 : (∏ p ∈ Finset.Ico 113 127, fastNumerator p) = 113 := by
  decide +kernel

theorem blockDen113 : (∏ p ∈ Finset.Ico 113 127, fastDenominator p) = 112 := by
  decide +kernel

theorem blockCount127 : Nat.count (fun p => fastPrime (127 + p) = true) 72 = 15 := by
  decide +kernel

theorem blockNum127 : (∏ p ∈ Finset.Ico 127 199, fastNumerator p) = 1239972173254215587984428332520981 := by
  decide +kernel

theorem blockDen127 : (∏ p ∈ Finset.Ico 127 199, fastDenominator p) = 1128143701163305120016262758400000 := by
  decide +kernel

theorem blockCount199 : Nat.count (fun p => fastPrime (199 + p) = true) 12 = 1 := by
  decide +kernel

theorem blockNum199 : (∏ p ∈ Finset.Ico 199 211, fastNumerator p) = 199 := by
  decide +kernel

theorem blockDen199 : (∏ p ∈ Finset.Ico 199 211, fastDenominator p) = 198 := by
  decide +kernel

theorem blockCount211 : Nat.count (fun p => fastPrime (211 + p) = true) 12 = 1 := by
  decide +kernel

theorem blockNum211 : (∏ p ∈ Finset.Ico 211 223, fastNumerator p) = 211 := by
  decide +kernel

theorem blockDen211 : (∏ p ∈ Finset.Ico 211 223, fastDenominator p) = 210 := by
  decide +kernel

theorem blockCount223 : Nat.count (fun p => fastPrime (223 + p) = true) 128 = 23 := by
  decide +kernel

theorem blockNum223 : (∏ p ∈ Finset.Ico 223 351, fastNumerator p) = 158919260990191833170861850858176983521501090331406057407 := by
  decide +kernel

theorem blockDen223 : (∏ p ∈ Finset.Ico 223 351, fastDenominator p) = 146145247766219287436910146258725378411130467123200000000 := by
  decide +kernel

theorem blockCount351 : Nat.count (fun p => fastPrime (351 + p) = true) 128 = 21 := by
  decide +kernel

theorem blockNum351 : (∏ p ∈ Finset.Ico 351 479, fastNumerator p) = 8351811668186547088472858458863024699330762152932460021 := by
  decide +kernel

theorem blockDen351 : (∏ p ∈ Finset.Ico 351 479, fastDenominator p) = 7935141565157847005735469950914317568439250793267200000 := by
  decide +kernel

theorem blockCount479 : Nat.count (fun p => fastPrime (479 + p) = true) 128 = 19 := by
  decide +kernel

theorem blockNum479 : (∏ p ∈ Finset.Ico 479 607, fastNumerator p) = 8692368918212168977026843289583475249758642792969063 := by
  decide +kernel

theorem blockDen479 : (∏ p ∈ Finset.Ico 479 607, fastDenominator p) = 8391619941473824549292056017818657813988114432000000 := by
  decide +kernel

theorem blockCount607 : Nat.count (fun p => fastPrime (607 + p) = true) 128 = 20 := by
  decide +kernel

theorem blockNum607 : (∏ p ∈ Finset.Ico 607 735, fastNumerator p) = 278523400824412587225090397118779465904334942655464398273 := by
  decide +kernel

theorem blockDen607 : (∏ p ∈ Finset.Ico 607 735, fastDenominator p) = 270241228214278544147629942416327166582875859451904000000 := by
  decide +kernel

theorem blockCount735 : Nat.count (fun p => fastPrime (735 + p) = true) 128 = 19 := by
  decide +kernel

theorem blockNum735 : (∏ p ∈ Finset.Ico 735 863, fastNumerator p) = 14182408780384612252455895847804001668809676781792781907 := by
  decide +kernel

theorem blockDen735 : (∏ p ∈ Finset.Ico 735 863, fastDenominator p) = 13848672724500029568711170024594605786146784935936000000 := by
  decide +kernel

theorem blockCount863 : Nat.count (fun p => fastPrime (863 + p) = true) 128 = 17 := by
  decide +kernel

theorem blockNum863 : (∏ p ∈ Finset.Ico 863 991, fastNumerator p) = 264358567471978182560807865325672057835634987726953 := by
  decide +kernel

theorem blockDen863 : (∏ p ∈ Finset.Ico 863 991, fastDenominator p) = 259536564669251860290207400170285627463811727360000 := by
  decide +kernel

theorem blockCount991 : Nat.count (fun p => fastPrime (991 + p) = true) 128 = 21 := by
  decide +kernel

theorem blockNum991 : (∏ p ∈ Finset.Ico 991 1119, fastNumerator p) = 3002546614936385267388486825665736802634381464561189231579193483 := by
  decide +kernel

theorem blockDen991 : (∏ p ∈ Finset.Ico 991 1119, fastDenominator p) = 2943235984049182139808543699298280161477228902816877117440000000 := by
  decide +kernel

theorem blockCount1119 : Nat.count (fun p => fastPrime (1119 + p) = true) 128 = 16 := by
  decide +kernel

theorem blockNum1119 : (∏ p ∈ Finset.Ico 1119 1247, fastNumerator p) = 15550933998409998403841921318569474270991385211207 := by
  decide +kernel

theorem blockDen1119 : (∏ p ∈ Finset.Ico 1119 1247, fastDenominator p) = 15342559396440373444705464156468167930019840000000 := by
  decide +kernel

theorem blockCount1247 : Nat.count (fun p => fastPrime (1247 + p) = true) 128 = 17 := by
  decide +kernel

theorem blockNum1247 : (∏ p ∈ Finset.Ico 1247 1375, fastNumerator p) = 93069721682219814659666826246935195264120662807079251 := by
  decide +kernel

theorem blockDen1247 : (∏ p ∈ Finset.Ico 1247 1375, fastDenominator p) = 91864867463397117561916645939443016235600157081600000 := by
  decide +kernel

theorem blockCount1375 : Nat.count (fun p => fastPrime (1375 + p) = true) 128 = 19 := by
  decide +kernel

theorem blockNum1375 : (∏ p ∈ Finset.Ico 1375 1503, fastNumerator p) = 1160708891637029827454650843295823720634384546433556203675411 := by
  decide +kernel

theorem blockDen1375 : (∏ p ∈ Finset.Ico 1375 1503, fastDenominator p) = 1145587358167328071780935873317825989697466979479610982400000 := by
  decide +kernel

theorem blockCount1503 : Nat.count (fun p => fastPrime (1503 + p) = true) 128 = 19 := by
  decide +kernel

theorem blockNum1503 : (∏ p ∈ Finset.Ico 1503 1631, fastNumerator p) = 5712190101833612679646197890447332494879433643769442928829697 := by
  decide +kernel

theorem blockDen1503 : (∏ p ∈ Finset.Ico 1503 1631, fastDenominator p) = 5643726828881040790859053483358219206415907333699796992000000 := by
  decide +kernel

theorem blockCount1631 : Nat.count (fun p => fastPrime (1631 + p) = true) 128 = 15 := by
  decide +kernel

theorem blockNum1631 : (∏ p ∈ Finset.Ico 1631 1759, fastNumerator p) = 2868586288826214973918564356303283252359334823359 := by
  decide +kernel

theorem blockDen1631 : (∏ p ∈ Finset.Ico 1631 1759, fastDenominator p) = 2843377514467367517992870080186476440184894259200 := by
  decide +kernel

theorem blockCount1759 : Nat.count (fun p => fastPrime (1759 + p) = true) 128 = 16 := by
  decide +kernel

theorem blockNum1759 : (∏ p ∈ Finset.Ico 1759 1887, fastNumerator p) = 15385332403701741212753830548333071461890819752482801 := by
  decide +kernel

theorem blockDen1759 : (∏ p ∈ Finset.Ico 1759 1887, fastDenominator p) = 15251100974534796121032011850361787756260098048000000 := by
  decide +kernel

theorem blockCount1887 : Nat.count (fun p => fastPrime (1887 + p) = true) 128 = 16 := by
  decide +kernel

theorem blockNum1887 : (∏ p ∈ Finset.Ico 1887 2015, fastNumerator p) = 46230106969230912617819552955667488289868979183721669 := by
  decide +kernel

theorem blockDen1887 : (∏ p ∈ Finset.Ico 1887 2015, fastDenominator p) = 45853479588640122698171368210478493766231523328000000 := by
  decide +kernel

theorem blockCount2015 : Nat.count (fun p => fastPrime (2015 + p) = true) 128 = 18 := by
  decide +kernel

theorem blockNum2015 : (∏ p ∈ Finset.Ico 2015 2143, fastNumerator p) = 544390197446887023907737594959735568566186326484708687656201 := by
  decide +kernel

theorem blockDen2015 : (∏ p ∈ Finset.Ico 2015 2143, fastDenominator p) = 539703968240514561922474683123810531202470572909962199040000 := by
  decide +kernel

theorem blockCount2143 : Nat.count (fun p => fastPrime (2143 + p) = true) 128 = 14 := by
  decide +kernel

theorem blockNum2143 : (∏ p ∈ Finset.Ico 2143 2271, fastNumerator p) = 67536082145775125916426943437371463269405494741 := by
  decide +kernel

theorem blockDen2143 : (∏ p ∈ Finset.Ico 2143 2271, fastDenominator p) = 67110000709750742342035164117753736121548800000 := by
  decide +kernel

theorem blockCount2271 : Nat.count (fun p => fastPrime (2271 + p) = true) 128 = 19 := by
  decide +kernel

theorem blockNum2271 : (∏ p ∈ Finset.Ico 2271 2399, fastNumerator p) = 10121724478739227704005839843687326792722564104534506319782929999 := by
  decide +kernel

theorem blockDen2271 : (∏ p ∈ Finset.Ico 2271 2399, fastDenominator p) = 10039746387045073274435656493472193845907530654710161735680000000 := by
  decide +kernel

theorem blockCount2399 : Nat.count (fun p => fastPrime (2399 + p) = true) 128 = 13 := by
  decide +kernel

theorem blockNum2399 : (∏ p ∈ Finset.Ico 2399 2527, fastNumerator p) = 115618224896700701391577178241800158822653619 := by
  decide +kernel

theorem blockDen2399 : (∏ p ∈ Finset.Ico 2399 2527, fastDenominator p) = 115006597998657555021198927539517108781056000 := by
  decide +kernel

theorem blockCount2527 : Nat.count (fun p => fastPrime (2527 + p) = true) 128 = 14 := by
  decide +kernel

theorem blockNum2527 : (∏ p ∈ Finset.Ico 2527 2655, fastNumerator p) = 587196047067746545320474245502995743065592563991 := by
  decide +kernel

theorem blockDen2527 : (∏ p ∈ Finset.Ico 2527 2655, fastDenominator p) = 584020586182213818683331347345799739185561600000 := by
  decide +kernel

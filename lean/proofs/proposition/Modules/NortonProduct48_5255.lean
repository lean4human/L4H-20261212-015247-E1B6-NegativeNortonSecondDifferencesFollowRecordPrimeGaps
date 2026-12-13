import NortonProduct48_5254

open scoped BigOperators

theorem product_check_48_5255 : 2 < productFrom 48 5255 := by
  rw [prime_segment (a := 223) (b := 51828) (by decide) prime_count_223 prime_count_51828,
    scaled_product]
  have hd : (0 : ℚ) < ↑(∏ p ∈ Finset.Ico 223 51828, denominatorAt p) := by
    exact_mod_cast denominator_pos 223 51828
  apply (lt_div_iff₀ hd).mpr
  suffices hx : 2 * (∏ p ∈ Finset.Ico 223 51828, denominatorAt p) < (∏ p ∈ Finset.Ico 223 51828, numeratorAt p) by exact_mod_cast hx
  rw [numerator_fast 223 51828 (by decide), denominator_fast 223 51828 (by decide),
    (interval_step (a := 223) (b := 26335) (c := 51828) (by decide) (by decide) fastNumerator
      (interval_step (a := 223) (b := 13279) (c := 26335) (by decide) (by decide) fastNumerator
      (interval_step (a := 223) (b := 6751) (c := 13279) (by decide) (by decide) fastNumerator
      (interval_step (a := 223) (b := 3423) (c := 6751) (by decide) (by decide) fastNumerator
      (interval_step (a := 223) (b := 1759) (c := 3423) (by decide) (by decide) fastNumerator
      (interval_step (a := 223) (b := 991) (c := 1759) (by decide) (by decide) fastNumerator
      (interval_step (a := 223) (b := 607) (c := 991) (by decide) (by decide) fastNumerator
      (interval_step (a := 223) (b := 351) (c := 607) (by decide) (by decide) fastNumerator
      blockNum223 (interval_step (a := 351) (b := 479) (c := 607) (by decide) (by decide) fastNumerator
      blockNum351 blockNum479)) (interval_step (a := 607) (b := 735) (c := 991) (by decide) (by decide) fastNumerator
      blockNum607 (interval_step (a := 735) (b := 863) (c := 991) (by decide) (by decide) fastNumerator
      blockNum735 blockNum863))) (interval_step (a := 991) (b := 1375) (c := 1759) (by decide) (by decide) fastNumerator
      (interval_step (a := 991) (b := 1119) (c := 1375) (by decide) (by decide) fastNumerator
      blockNum991 (interval_step (a := 1119) (b := 1247) (c := 1375) (by decide) (by decide) fastNumerator
      blockNum1119 blockNum1247)) (interval_step (a := 1375) (b := 1503) (c := 1759) (by decide) (by decide) fastNumerator
      blockNum1375 (interval_step (a := 1503) (b := 1631) (c := 1759) (by decide) (by decide) fastNumerator
      blockNum1503 blockNum1631)))) (interval_step (a := 1759) (b := 2527) (c := 3423) (by decide) (by decide) fastNumerator
      (interval_step (a := 1759) (b := 2143) (c := 2527) (by decide) (by decide) fastNumerator
      (interval_step (a := 1759) (b := 1887) (c := 2143) (by decide) (by decide) fastNumerator
      blockNum1759 (interval_step (a := 1887) (b := 2015) (c := 2143) (by decide) (by decide) fastNumerator
      blockNum1887 blockNum2015)) (interval_step (a := 2143) (b := 2271) (c := 2527) (by decide) (by decide) fastNumerator
      blockNum2143 (interval_step (a := 2271) (b := 2399) (c := 2527) (by decide) (by decide) fastNumerator
      blockNum2271 blockNum2399))) (interval_step (a := 2527) (b := 2911) (c := 3423) (by decide) (by decide) fastNumerator
      (interval_step (a := 2527) (b := 2655) (c := 2911) (by decide) (by decide) fastNumerator
      blockNum2527 (interval_step (a := 2655) (b := 2783) (c := 2911) (by decide) (by decide) fastNumerator
      blockNum2655 blockNum2783)) (interval_step (a := 2911) (b := 3167) (c := 3423) (by decide) (by decide) fastNumerator
      (interval_step (a := 2911) (b := 3039) (c := 3167) (by decide) (by decide) fastNumerator
      blockNum2911 blockNum3039) (interval_step (a := 3167) (b := 3295) (c := 3423) (by decide) (by decide) fastNumerator
      blockNum3167 blockNum3295))))) (interval_step (a := 3423) (b := 5087) (c := 6751) (by decide) (by decide) fastNumerator
      (interval_step (a := 3423) (b := 4191) (c := 5087) (by decide) (by decide) fastNumerator
      (interval_step (a := 3423) (b := 3807) (c := 4191) (by decide) (by decide) fastNumerator
      (interval_step (a := 3423) (b := 3551) (c := 3807) (by decide) (by decide) fastNumerator
      blockNum3423 (interval_step (a := 3551) (b := 3679) (c := 3807) (by decide) (by decide) fastNumerator
      blockNum3551 blockNum3679)) (interval_step (a := 3807) (b := 3935) (c := 4191) (by decide) (by decide) fastNumerator
      blockNum3807 (interval_step (a := 3935) (b := 4063) (c := 4191) (by decide) (by decide) fastNumerator
      blockNum3935 blockNum4063))) (interval_step (a := 4191) (b := 4575) (c := 5087) (by decide) (by decide) fastNumerator
      (interval_step (a := 4191) (b := 4319) (c := 4575) (by decide) (by decide) fastNumerator
      blockNum4191 (interval_step (a := 4319) (b := 4447) (c := 4575) (by decide) (by decide) fastNumerator
      blockNum4319 blockNum4447)) (interval_step (a := 4575) (b := 4831) (c := 5087) (by decide) (by decide) fastNumerator
      (interval_step (a := 4575) (b := 4703) (c := 4831) (by decide) (by decide) fastNumerator
      blockNum4575 blockNum4703) (interval_step (a := 4831) (b := 4959) (c := 5087) (by decide) (by decide) fastNumerator
      blockNum4831 blockNum4959)))) (interval_step (a := 5087) (b := 5855) (c := 6751) (by decide) (by decide) fastNumerator
      (interval_step (a := 5087) (b := 5471) (c := 5855) (by decide) (by decide) fastNumerator
      (interval_step (a := 5087) (b := 5215) (c := 5471) (by decide) (by decide) fastNumerator
      blockNum5087 (interval_step (a := 5215) (b := 5343) (c := 5471) (by decide) (by decide) fastNumerator
      blockNum5215 blockNum5343)) (interval_step (a := 5471) (b := 5599) (c := 5855) (by decide) (by decide) fastNumerator
      blockNum5471 (interval_step (a := 5599) (b := 5727) (c := 5855) (by decide) (by decide) fastNumerator
      blockNum5599 blockNum5727))) (interval_step (a := 5855) (b := 6239) (c := 6751) (by decide) (by decide) fastNumerator
      (interval_step (a := 5855) (b := 5983) (c := 6239) (by decide) (by decide) fastNumerator
      blockNum5855 (interval_step (a := 5983) (b := 6111) (c := 6239) (by decide) (by decide) fastNumerator
      blockNum5983 blockNum6111)) (interval_step (a := 6239) (b := 6495) (c := 6751) (by decide) (by decide) fastNumerator
      (interval_step (a := 6239) (b := 6367) (c := 6495) (by decide) (by decide) fastNumerator
      blockNum6239 blockNum6367) (interval_step (a := 6495) (b := 6623) (c := 6751) (by decide) (by decide) fastNumerator
      blockNum6495 blockNum6623)))))) (interval_step (a := 6751) (b := 9951) (c := 13279) (by decide) (by decide) fastNumerator
      (interval_step (a := 6751) (b := 8287) (c := 9951) (by decide) (by decide) fastNumerator
      (interval_step (a := 6751) (b := 7519) (c := 8287) (by decide) (by decide) fastNumerator
      (interval_step (a := 6751) (b := 7135) (c := 7519) (by decide) (by decide) fastNumerator
      (interval_step (a := 6751) (b := 6879) (c := 7135) (by decide) (by decide) fastNumerator
      blockNum6751 (interval_step (a := 6879) (b := 7007) (c := 7135) (by decide) (by decide) fastNumerator
      blockNum6879 blockNum7007)) (interval_step (a := 7135) (b := 7263) (c := 7519) (by decide) (by decide) fastNumerator
      blockNum7135 (interval_step (a := 7263) (b := 7391) (c := 7519) (by decide) (by decide) fastNumerator
      blockNum7263 blockNum7391))) (interval_step (a := 7519) (b := 7903) (c := 8287) (by decide) (by decide) fastNumerator
      (interval_step (a := 7519) (b := 7647) (c := 7903) (by decide) (by decide) fastNumerator
      blockNum7519 (interval_step (a := 7647) (b := 7775) (c := 7903) (by decide) (by decide) fastNumerator
      blockNum7647 blockNum7775)) (interval_step (a := 7903) (b := 8031) (c := 8287) (by decide) (by decide) fastNumerator
      blockNum7903 (interval_step (a := 8031) (b := 8159) (c := 8287) (by decide) (by decide) fastNumerator
      blockNum8031 blockNum8159)))) (interval_step (a := 8287) (b := 9055) (c := 9951) (by decide) (by decide) fastNumerator
      (interval_step (a := 8287) (b := 8671) (c := 9055) (by decide) (by decide) fastNumerator
      (interval_step (a := 8287) (b := 8415) (c := 8671) (by decide) (by decide) fastNumerator
      blockNum8287 (interval_step (a := 8415) (b := 8543) (c := 8671) (by decide) (by decide) fastNumerator
      blockNum8415 blockNum8543)) (interval_step (a := 8671) (b := 8799) (c := 9055) (by decide) (by decide) fastNumerator
      blockNum8671 (interval_step (a := 8799) (b := 8927) (c := 9055) (by decide) (by decide) fastNumerator
      blockNum8799 blockNum8927))) (interval_step (a := 9055) (b := 9439) (c := 9951) (by decide) (by decide) fastNumerator
      (interval_step (a := 9055) (b := 9183) (c := 9439) (by decide) (by decide) fastNumerator
      blockNum9055 (interval_step (a := 9183) (b := 9311) (c := 9439) (by decide) (by decide) fastNumerator
      blockNum9183 blockNum9311)) (interval_step (a := 9439) (b := 9695) (c := 9951) (by decide) (by decide) fastNumerator
      (interval_step (a := 9439) (b := 9567) (c := 9695) (by decide) (by decide) fastNumerator
      blockNum9439 blockNum9567) (interval_step (a := 9695) (b := 9823) (c := 9951) (by decide) (by decide) fastNumerator
      blockNum9695 blockNum9823))))) (interval_step (a := 9951) (b := 11615) (c := 13279) (by decide) (by decide) fastNumerator
      (interval_step (a := 9951) (b := 10719) (c := 11615) (by decide) (by decide) fastNumerator
      (interval_step (a := 9951) (b := 10335) (c := 10719) (by decide) (by decide) fastNumerator
      (interval_step (a := 9951) (b := 10079) (c := 10335) (by decide) (by decide) fastNumerator
      blockNum9951 (interval_step (a := 10079) (b := 10207) (c := 10335) (by decide) (by decide) fastNumerator
      blockNum10079 blockNum10207)) (interval_step (a := 10335) (b := 10463) (c := 10719) (by decide) (by decide) fastNumerator
      blockNum10335 (interval_step (a := 10463) (b := 10591) (c := 10719) (by decide) (by decide) fastNumerator
      blockNum10463 blockNum10591))) (interval_step (a := 10719) (b := 11103) (c := 11615) (by decide) (by decide) fastNumerator
      (interval_step (a := 10719) (b := 10847) (c := 11103) (by decide) (by decide) fastNumerator
      blockNum10719 (interval_step (a := 10847) (b := 10975) (c := 11103) (by decide) (by decide) fastNumerator
      blockNum10847 blockNum10975)) (interval_step (a := 11103) (b := 11359) (c := 11615) (by decide) (by decide) fastNumerator
      (interval_step (a := 11103) (b := 11231) (c := 11359) (by decide) (by decide) fastNumerator
      blockNum11103 blockNum11231) (interval_step (a := 11359) (b := 11487) (c := 11615) (by decide) (by decide) fastNumerator
      blockNum11359 blockNum11487)))) (interval_step (a := 11615) (b := 12383) (c := 13279) (by decide) (by decide) fastNumerator
      (interval_step (a := 11615) (b := 11999) (c := 12383) (by decide) (by decide) fastNumerator
      (interval_step (a := 11615) (b := 11743) (c := 11999) (by decide) (by decide) fastNumerator
      blockNum11615 (interval_step (a := 11743) (b := 11871) (c := 11999) (by decide) (by decide) fastNumerator
      blockNum11743 blockNum11871)) (interval_step (a := 11999) (b := 12127) (c := 12383) (by decide) (by decide) fastNumerator
      blockNum11999 (interval_step (a := 12127) (b := 12255) (c := 12383) (by decide) (by decide) fastNumerator
      blockNum12127 blockNum12255))) (interval_step (a := 12383) (b := 12767) (c := 13279) (by decide) (by decide) fastNumerator
      (interval_step (a := 12383) (b := 12511) (c := 12767) (by decide) (by decide) fastNumerator
      blockNum12383 (interval_step (a := 12511) (b := 12639) (c := 12767) (by decide) (by decide) fastNumerator
      blockNum12511 blockNum12639)) (interval_step (a := 12767) (b := 13023) (c := 13279) (by decide) (by decide) fastNumerator
      (interval_step (a := 12767) (b := 12895) (c := 13023) (by decide) (by decide) fastNumerator
      blockNum12767 blockNum12895) (interval_step (a := 13023) (b := 13151) (c := 13279) (by decide) (by decide) fastNumerator
      blockNum13023 blockNum13151))))))) (interval_step (a := 13279) (b := 19807) (c := 26335) (by decide) (by decide) fastNumerator
      (interval_step (a := 13279) (b := 16479) (c := 19807) (by decide) (by decide) fastNumerator
      (interval_step (a := 13279) (b := 14815) (c := 16479) (by decide) (by decide) fastNumerator
      (interval_step (a := 13279) (b := 14047) (c := 14815) (by decide) (by decide) fastNumerator
      (interval_step (a := 13279) (b := 13663) (c := 14047) (by decide) (by decide) fastNumerator
      (interval_step (a := 13279) (b := 13407) (c := 13663) (by decide) (by decide) fastNumerator
      blockNum13279 (interval_step (a := 13407) (b := 13535) (c := 13663) (by decide) (by decide) fastNumerator
      blockNum13407 blockNum13535)) (interval_step (a := 13663) (b := 13791) (c := 14047) (by decide) (by decide) fastNumerator
      blockNum13663 (interval_step (a := 13791) (b := 13919) (c := 14047) (by decide) (by decide) fastNumerator
      blockNum13791 blockNum13919))) (interval_step (a := 14047) (b := 14431) (c := 14815) (by decide) (by decide) fastNumerator
      (interval_step (a := 14047) (b := 14175) (c := 14431) (by decide) (by decide) fastNumerator
      blockNum14047 (interval_step (a := 14175) (b := 14303) (c := 14431) (by decide) (by decide) fastNumerator
      blockNum14175 blockNum14303)) (interval_step (a := 14431) (b := 14559) (c := 14815) (by decide) (by decide) fastNumerator
      blockNum14431 (interval_step (a := 14559) (b := 14687) (c := 14815) (by decide) (by decide) fastNumerator
      blockNum14559 blockNum14687)))) (interval_step (a := 14815) (b := 15583) (c := 16479) (by decide) (by decide) fastNumerator
      (interval_step (a := 14815) (b := 15199) (c := 15583) (by decide) (by decide) fastNumerator
      (interval_step (a := 14815) (b := 14943) (c := 15199) (by decide) (by decide) fastNumerator
      blockNum14815 (interval_step (a := 14943) (b := 15071) (c := 15199) (by decide) (by decide) fastNumerator
      blockNum14943 blockNum15071)) (interval_step (a := 15199) (b := 15327) (c := 15583) (by decide) (by decide) fastNumerator
      blockNum15199 (interval_step (a := 15327) (b := 15455) (c := 15583) (by decide) (by decide) fastNumerator
      blockNum15327 blockNum15455))) (interval_step (a := 15583) (b := 15967) (c := 16479) (by decide) (by decide) fastNumerator
      (interval_step (a := 15583) (b := 15711) (c := 15967) (by decide) (by decide) fastNumerator
      blockNum15583 (interval_step (a := 15711) (b := 15839) (c := 15967) (by decide) (by decide) fastNumerator
      blockNum15711 blockNum15839)) (interval_step (a := 15967) (b := 16223) (c := 16479) (by decide) (by decide) fastNumerator
      (interval_step (a := 15967) (b := 16095) (c := 16223) (by decide) (by decide) fastNumerator
      blockNum15967 blockNum16095) (interval_step (a := 16223) (b := 16351) (c := 16479) (by decide) (by decide) fastNumerator
      blockNum16223 blockNum16351))))) (interval_step (a := 16479) (b := 18143) (c := 19807) (by decide) (by decide) fastNumerator
      (interval_step (a := 16479) (b := 17247) (c := 18143) (by decide) (by decide) fastNumerator
      (interval_step (a := 16479) (b := 16863) (c := 17247) (by decide) (by decide) fastNumerator
      (interval_step (a := 16479) (b := 16607) (c := 16863) (by decide) (by decide) fastNumerator
      blockNum16479 (interval_step (a := 16607) (b := 16735) (c := 16863) (by decide) (by decide) fastNumerator
      blockNum16607 blockNum16735)) (interval_step (a := 16863) (b := 16991) (c := 17247) (by decide) (by decide) fastNumerator
      blockNum16863 (interval_step (a := 16991) (b := 17119) (c := 17247) (by decide) (by decide) fastNumerator
      blockNum16991 blockNum17119))) (interval_step (a := 17247) (b := 17631) (c := 18143) (by decide) (by decide) fastNumerator
      (interval_step (a := 17247) (b := 17375) (c := 17631) (by decide) (by decide) fastNumerator
      blockNum17247 (interval_step (a := 17375) (b := 17503) (c := 17631) (by decide) (by decide) fastNumerator
      blockNum17375 blockNum17503)) (interval_step (a := 17631) (b := 17887) (c := 18143) (by decide) (by decide) fastNumerator
      (interval_step (a := 17631) (b := 17759) (c := 17887) (by decide) (by decide) fastNumerator
      blockNum17631 blockNum17759) (interval_step (a := 17887) (b := 18015) (c := 18143) (by decide) (by decide) fastNumerator
      blockNum17887 blockNum18015)))) (interval_step (a := 18143) (b := 18911) (c := 19807) (by decide) (by decide) fastNumerator
      (interval_step (a := 18143) (b := 18527) (c := 18911) (by decide) (by decide) fastNumerator
      (interval_step (a := 18143) (b := 18271) (c := 18527) (by decide) (by decide) fastNumerator
      blockNum18143 (interval_step (a := 18271) (b := 18399) (c := 18527) (by decide) (by decide) fastNumerator
      blockNum18271 blockNum18399)) (interval_step (a := 18527) (b := 18655) (c := 18911) (by decide) (by decide) fastNumerator
      blockNum18527 (interval_step (a := 18655) (b := 18783) (c := 18911) (by decide) (by decide) fastNumerator
      blockNum18655 blockNum18783))) (interval_step (a := 18911) (b := 19295) (c := 19807) (by decide) (by decide) fastNumerator
      (interval_step (a := 18911) (b := 19039) (c := 19295) (by decide) (by decide) fastNumerator
      blockNum18911 (interval_step (a := 19039) (b := 19167) (c := 19295) (by decide) (by decide) fastNumerator
      blockNum19039 blockNum19167)) (interval_step (a := 19295) (b := 19551) (c := 19807) (by decide) (by decide) fastNumerator
      (interval_step (a := 19295) (b := 19423) (c := 19551) (by decide) (by decide) fastNumerator
      blockNum19295 blockNum19423) (interval_step (a := 19551) (b := 19679) (c := 19807) (by decide) (by decide) fastNumerator
      blockNum19551 blockNum19679)))))) (interval_step (a := 19807) (b := 23007) (c := 26335) (by decide) (by decide) fastNumerator
      (interval_step (a := 19807) (b := 21343) (c := 23007) (by decide) (by decide) fastNumerator
      (interval_step (a := 19807) (b := 20575) (c := 21343) (by decide) (by decide) fastNumerator
      (interval_step (a := 19807) (b := 20191) (c := 20575) (by decide) (by decide) fastNumerator
      (interval_step (a := 19807) (b := 19935) (c := 20191) (by decide) (by decide) fastNumerator
      blockNum19807 (interval_step (a := 19935) (b := 20063) (c := 20191) (by decide) (by decide) fastNumerator
      blockNum19935 blockNum20063)) (interval_step (a := 20191) (b := 20319) (c := 20575) (by decide) (by decide) fastNumerator
      blockNum20191 (interval_step (a := 20319) (b := 20447) (c := 20575) (by decide) (by decide) fastNumerator
      blockNum20319 blockNum20447))) (interval_step (a := 20575) (b := 20959) (c := 21343) (by decide) (by decide) fastNumerator
      (interval_step (a := 20575) (b := 20703) (c := 20959) (by decide) (by decide) fastNumerator
      blockNum20575 (interval_step (a := 20703) (b := 20831) (c := 20959) (by decide) (by decide) fastNumerator
      blockNum20703 blockNum20831)) (interval_step (a := 20959) (b := 21087) (c := 21343) (by decide) (by decide) fastNumerator
      blockNum20959 (interval_step (a := 21087) (b := 21215) (c := 21343) (by decide) (by decide) fastNumerator
      blockNum21087 blockNum21215)))) (interval_step (a := 21343) (b := 22111) (c := 23007) (by decide) (by decide) fastNumerator
      (interval_step (a := 21343) (b := 21727) (c := 22111) (by decide) (by decide) fastNumerator
      (interval_step (a := 21343) (b := 21471) (c := 21727) (by decide) (by decide) fastNumerator
      blockNum21343 (interval_step (a := 21471) (b := 21599) (c := 21727) (by decide) (by decide) fastNumerator
      blockNum21471 blockNum21599)) (interval_step (a := 21727) (b := 21855) (c := 22111) (by decide) (by decide) fastNumerator
      blockNum21727 (interval_step (a := 21855) (b := 21983) (c := 22111) (by decide) (by decide) fastNumerator
      blockNum21855 blockNum21983))) (interval_step (a := 22111) (b := 22495) (c := 23007) (by decide) (by decide) fastNumerator
      (interval_step (a := 22111) (b := 22239) (c := 22495) (by decide) (by decide) fastNumerator
      blockNum22111 (interval_step (a := 22239) (b := 22367) (c := 22495) (by decide) (by decide) fastNumerator
      blockNum22239 blockNum22367)) (interval_step (a := 22495) (b := 22751) (c := 23007) (by decide) (by decide) fastNumerator
      (interval_step (a := 22495) (b := 22623) (c := 22751) (by decide) (by decide) fastNumerator
      blockNum22495 blockNum22623) (interval_step (a := 22751) (b := 22879) (c := 23007) (by decide) (by decide) fastNumerator
      blockNum22751 blockNum22879))))) (interval_step (a := 23007) (b := 24671) (c := 26335) (by decide) (by decide) fastNumerator
      (interval_step (a := 23007) (b := 23775) (c := 24671) (by decide) (by decide) fastNumerator
      (interval_step (a := 23007) (b := 23391) (c := 23775) (by decide) (by decide) fastNumerator
      (interval_step (a := 23007) (b := 23135) (c := 23391) (by decide) (by decide) fastNumerator
      blockNum23007 (interval_step (a := 23135) (b := 23263) (c := 23391) (by decide) (by decide) fastNumerator
      blockNum23135 blockNum23263)) (interval_step (a := 23391) (b := 23519) (c := 23775) (by decide) (by decide) fastNumerator
      blockNum23391 (interval_step (a := 23519) (b := 23647) (c := 23775) (by decide) (by decide) fastNumerator
      blockNum23519 blockNum23647))) (interval_step (a := 23775) (b := 24159) (c := 24671) (by decide) (by decide) fastNumerator
      (interval_step (a := 23775) (b := 23903) (c := 24159) (by decide) (by decide) fastNumerator
      blockNum23775 (interval_step (a := 23903) (b := 24031) (c := 24159) (by decide) (by decide) fastNumerator
      blockNum23903 blockNum24031)) (interval_step (a := 24159) (b := 24415) (c := 24671) (by decide) (by decide) fastNumerator
      (interval_step (a := 24159) (b := 24287) (c := 24415) (by decide) (by decide) fastNumerator
      blockNum24159 blockNum24287) (interval_step (a := 24415) (b := 24543) (c := 24671) (by decide) (by decide) fastNumerator
      blockNum24415 blockNum24543)))) (interval_step (a := 24671) (b := 25439) (c := 26335) (by decide) (by decide) fastNumerator
      (interval_step (a := 24671) (b := 25055) (c := 25439) (by decide) (by decide) fastNumerator
      (interval_step (a := 24671) (b := 24799) (c := 25055) (by decide) (by decide) fastNumerator
      blockNum24671 (interval_step (a := 24799) (b := 24927) (c := 25055) (by decide) (by decide) fastNumerator
      blockNum24799 blockNum24927)) (interval_step (a := 25055) (b := 25183) (c := 25439) (by decide) (by decide) fastNumerator
      blockNum25055 (interval_step (a := 25183) (b := 25311) (c := 25439) (by decide) (by decide) fastNumerator
      blockNum25183 blockNum25311))) (interval_step (a := 25439) (b := 25823) (c := 26335) (by decide) (by decide) fastNumerator
      (interval_step (a := 25439) (b := 25567) (c := 25823) (by decide) (by decide) fastNumerator
      blockNum25439 (interval_step (a := 25567) (b := 25695) (c := 25823) (by decide) (by decide) fastNumerator
      blockNum25567 blockNum25695)) (interval_step (a := 25823) (b := 26079) (c := 26335) (by decide) (by decide) fastNumerator
      (interval_step (a := 25823) (b := 25951) (c := 26079) (by decide) (by decide) fastNumerator
      blockNum25823 blockNum25951) (interval_step (a := 26079) (b := 26207) (c := 26335) (by decide) (by decide) fastNumerator
      blockNum26079 blockNum26207)))))))) (interval_step (a := 26335) (b := 39391) (c := 51828) (by decide) (by decide) fastNumerator
      (interval_step (a := 26335) (b := 32863) (c := 39391) (by decide) (by decide) fastNumerator
      (interval_step (a := 26335) (b := 29535) (c := 32863) (by decide) (by decide) fastNumerator
      (interval_step (a := 26335) (b := 27871) (c := 29535) (by decide) (by decide) fastNumerator
      (interval_step (a := 26335) (b := 27103) (c := 27871) (by decide) (by decide) fastNumerator
      (interval_step (a := 26335) (b := 26719) (c := 27103) (by decide) (by decide) fastNumerator
      (interval_step (a := 26335) (b := 26463) (c := 26719) (by decide) (by decide) fastNumerator
      blockNum26335 (interval_step (a := 26463) (b := 26591) (c := 26719) (by decide) (by decide) fastNumerator
      blockNum26463 blockNum26591)) (interval_step (a := 26719) (b := 26847) (c := 27103) (by decide) (by decide) fastNumerator
      blockNum26719 (interval_step (a := 26847) (b := 26975) (c := 27103) (by decide) (by decide) fastNumerator
      blockNum26847 blockNum26975))) (interval_step (a := 27103) (b := 27487) (c := 27871) (by decide) (by decide) fastNumerator
      (interval_step (a := 27103) (b := 27231) (c := 27487) (by decide) (by decide) fastNumerator
      blockNum27103 (interval_step (a := 27231) (b := 27359) (c := 27487) (by decide) (by decide) fastNumerator
      blockNum27231 blockNum27359)) (interval_step (a := 27487) (b := 27615) (c := 27871) (by decide) (by decide) fastNumerator
      blockNum27487 (interval_step (a := 27615) (b := 27743) (c := 27871) (by decide) (by decide) fastNumerator
      blockNum27615 blockNum27743)))) (interval_step (a := 27871) (b := 28639) (c := 29535) (by decide) (by decide) fastNumerator
      (interval_step (a := 27871) (b := 28255) (c := 28639) (by decide) (by decide) fastNumerator
      (interval_step (a := 27871) (b := 27999) (c := 28255) (by decide) (by decide) fastNumerator
      blockNum27871 (interval_step (a := 27999) (b := 28127) (c := 28255) (by decide) (by decide) fastNumerator
      blockNum27999 blockNum28127)) (interval_step (a := 28255) (b := 28383) (c := 28639) (by decide) (by decide) fastNumerator
      blockNum28255 (interval_step (a := 28383) (b := 28511) (c := 28639) (by decide) (by decide) fastNumerator
      blockNum28383 blockNum28511))) (interval_step (a := 28639) (b := 29023) (c := 29535) (by decide) (by decide) fastNumerator
      (interval_step (a := 28639) (b := 28767) (c := 29023) (by decide) (by decide) fastNumerator
      blockNum28639 (interval_step (a := 28767) (b := 28895) (c := 29023) (by decide) (by decide) fastNumerator
      blockNum28767 blockNum28895)) (interval_step (a := 29023) (b := 29279) (c := 29535) (by decide) (by decide) fastNumerator
      (interval_step (a := 29023) (b := 29151) (c := 29279) (by decide) (by decide) fastNumerator
      blockNum29023 blockNum29151) (interval_step (a := 29279) (b := 29407) (c := 29535) (by decide) (by decide) fastNumerator
      blockNum29279 blockNum29407))))) (interval_step (a := 29535) (b := 31199) (c := 32863) (by decide) (by decide) fastNumerator
      (interval_step (a := 29535) (b := 30303) (c := 31199) (by decide) (by decide) fastNumerator
      (interval_step (a := 29535) (b := 29919) (c := 30303) (by decide) (by decide) fastNumerator
      (interval_step (a := 29535) (b := 29663) (c := 29919) (by decide) (by decide) fastNumerator
      blockNum29535 (interval_step (a := 29663) (b := 29791) (c := 29919) (by decide) (by decide) fastNumerator
      blockNum29663 blockNum29791)) (interval_step (a := 29919) (b := 30047) (c := 30303) (by decide) (by decide) fastNumerator
      blockNum29919 (interval_step (a := 30047) (b := 30175) (c := 30303) (by decide) (by decide) fastNumerator
      blockNum30047 blockNum30175))) (interval_step (a := 30303) (b := 30687) (c := 31199) (by decide) (by decide) fastNumerator
      (interval_step (a := 30303) (b := 30431) (c := 30687) (by decide) (by decide) fastNumerator
      blockNum30303 (interval_step (a := 30431) (b := 30559) (c := 30687) (by decide) (by decide) fastNumerator
      blockNum30431 blockNum30559)) (interval_step (a := 30687) (b := 30943) (c := 31199) (by decide) (by decide) fastNumerator
      (interval_step (a := 30687) (b := 30815) (c := 30943) (by decide) (by decide) fastNumerator
      blockNum30687 blockNum30815) (interval_step (a := 30943) (b := 31071) (c := 31199) (by decide) (by decide) fastNumerator
      blockNum30943 blockNum31071)))) (interval_step (a := 31199) (b := 31967) (c := 32863) (by decide) (by decide) fastNumerator
      (interval_step (a := 31199) (b := 31583) (c := 31967) (by decide) (by decide) fastNumerator
      (interval_step (a := 31199) (b := 31327) (c := 31583) (by decide) (by decide) fastNumerator
      blockNum31199 (interval_step (a := 31327) (b := 31455) (c := 31583) (by decide) (by decide) fastNumerator
      blockNum31327 blockNum31455)) (interval_step (a := 31583) (b := 31711) (c := 31967) (by decide) (by decide) fastNumerator
      blockNum31583 (interval_step (a := 31711) (b := 31839) (c := 31967) (by decide) (by decide) fastNumerator
      blockNum31711 blockNum31839))) (interval_step (a := 31967) (b := 32351) (c := 32863) (by decide) (by decide) fastNumerator
      (interval_step (a := 31967) (b := 32095) (c := 32351) (by decide) (by decide) fastNumerator
      blockNum31967 (interval_step (a := 32095) (b := 32223) (c := 32351) (by decide) (by decide) fastNumerator
      blockNum32095 blockNum32223)) (interval_step (a := 32351) (b := 32607) (c := 32863) (by decide) (by decide) fastNumerator
      (interval_step (a := 32351) (b := 32479) (c := 32607) (by decide) (by decide) fastNumerator
      blockNum32351 blockNum32479) (interval_step (a := 32607) (b := 32735) (c := 32863) (by decide) (by decide) fastNumerator
      blockNum32607 blockNum32735)))))) (interval_step (a := 32863) (b := 36063) (c := 39391) (by decide) (by decide) fastNumerator
      (interval_step (a := 32863) (b := 34399) (c := 36063) (by decide) (by decide) fastNumerator
      (interval_step (a := 32863) (b := 33631) (c := 34399) (by decide) (by decide) fastNumerator
      (interval_step (a := 32863) (b := 33247) (c := 33631) (by decide) (by decide) fastNumerator
      (interval_step (a := 32863) (b := 32991) (c := 33247) (by decide) (by decide) fastNumerator
      blockNum32863 (interval_step (a := 32991) (b := 33119) (c := 33247) (by decide) (by decide) fastNumerator
      blockNum32991 blockNum33119)) (interval_step (a := 33247) (b := 33375) (c := 33631) (by decide) (by decide) fastNumerator
      blockNum33247 (interval_step (a := 33375) (b := 33503) (c := 33631) (by decide) (by decide) fastNumerator
      blockNum33375 blockNum33503))) (interval_step (a := 33631) (b := 34015) (c := 34399) (by decide) (by decide) fastNumerator
      (interval_step (a := 33631) (b := 33759) (c := 34015) (by decide) (by decide) fastNumerator
      blockNum33631 (interval_step (a := 33759) (b := 33887) (c := 34015) (by decide) (by decide) fastNumerator
      blockNum33759 blockNum33887)) (interval_step (a := 34015) (b := 34143) (c := 34399) (by decide) (by decide) fastNumerator
      blockNum34015 (interval_step (a := 34143) (b := 34271) (c := 34399) (by decide) (by decide) fastNumerator
      blockNum34143 blockNum34271)))) (interval_step (a := 34399) (b := 35167) (c := 36063) (by decide) (by decide) fastNumerator
      (interval_step (a := 34399) (b := 34783) (c := 35167) (by decide) (by decide) fastNumerator
      (interval_step (a := 34399) (b := 34527) (c := 34783) (by decide) (by decide) fastNumerator
      blockNum34399 (interval_step (a := 34527) (b := 34655) (c := 34783) (by decide) (by decide) fastNumerator
      blockNum34527 blockNum34655)) (interval_step (a := 34783) (b := 34911) (c := 35167) (by decide) (by decide) fastNumerator
      blockNum34783 (interval_step (a := 34911) (b := 35039) (c := 35167) (by decide) (by decide) fastNumerator
      blockNum34911 blockNum35039))) (interval_step (a := 35167) (b := 35551) (c := 36063) (by decide) (by decide) fastNumerator
      (interval_step (a := 35167) (b := 35295) (c := 35551) (by decide) (by decide) fastNumerator
      blockNum35167 (interval_step (a := 35295) (b := 35423) (c := 35551) (by decide) (by decide) fastNumerator
      blockNum35295 blockNum35423)) (interval_step (a := 35551) (b := 35807) (c := 36063) (by decide) (by decide) fastNumerator
      (interval_step (a := 35551) (b := 35679) (c := 35807) (by decide) (by decide) fastNumerator
      blockNum35551 blockNum35679) (interval_step (a := 35807) (b := 35935) (c := 36063) (by decide) (by decide) fastNumerator
      blockNum35807 blockNum35935))))) (interval_step (a := 36063) (b := 37727) (c := 39391) (by decide) (by decide) fastNumerator
      (interval_step (a := 36063) (b := 36831) (c := 37727) (by decide) (by decide) fastNumerator
      (interval_step (a := 36063) (b := 36447) (c := 36831) (by decide) (by decide) fastNumerator
      (interval_step (a := 36063) (b := 36191) (c := 36447) (by decide) (by decide) fastNumerator
      blockNum36063 (interval_step (a := 36191) (b := 36319) (c := 36447) (by decide) (by decide) fastNumerator
      blockNum36191 blockNum36319)) (interval_step (a := 36447) (b := 36575) (c := 36831) (by decide) (by decide) fastNumerator
      blockNum36447 (interval_step (a := 36575) (b := 36703) (c := 36831) (by decide) (by decide) fastNumerator
      blockNum36575 blockNum36703))) (interval_step (a := 36831) (b := 37215) (c := 37727) (by decide) (by decide) fastNumerator
      (interval_step (a := 36831) (b := 36959) (c := 37215) (by decide) (by decide) fastNumerator
      blockNum36831 (interval_step (a := 36959) (b := 37087) (c := 37215) (by decide) (by decide) fastNumerator
      blockNum36959 blockNum37087)) (interval_step (a := 37215) (b := 37471) (c := 37727) (by decide) (by decide) fastNumerator
      (interval_step (a := 37215) (b := 37343) (c := 37471) (by decide) (by decide) fastNumerator
      blockNum37215 blockNum37343) (interval_step (a := 37471) (b := 37599) (c := 37727) (by decide) (by decide) fastNumerator
      blockNum37471 blockNum37599)))) (interval_step (a := 37727) (b := 38495) (c := 39391) (by decide) (by decide) fastNumerator
      (interval_step (a := 37727) (b := 38111) (c := 38495) (by decide) (by decide) fastNumerator
      (interval_step (a := 37727) (b := 37855) (c := 38111) (by decide) (by decide) fastNumerator
      blockNum37727 (interval_step (a := 37855) (b := 37983) (c := 38111) (by decide) (by decide) fastNumerator
      blockNum37855 blockNum37983)) (interval_step (a := 38111) (b := 38239) (c := 38495) (by decide) (by decide) fastNumerator
      blockNum38111 (interval_step (a := 38239) (b := 38367) (c := 38495) (by decide) (by decide) fastNumerator
      blockNum38239 blockNum38367))) (interval_step (a := 38495) (b := 38879) (c := 39391) (by decide) (by decide) fastNumerator
      (interval_step (a := 38495) (b := 38623) (c := 38879) (by decide) (by decide) fastNumerator
      blockNum38495 (interval_step (a := 38623) (b := 38751) (c := 38879) (by decide) (by decide) fastNumerator
      blockNum38623 blockNum38751)) (interval_step (a := 38879) (b := 39135) (c := 39391) (by decide) (by decide) fastNumerator
      (interval_step (a := 38879) (b := 39007) (c := 39135) (by decide) (by decide) fastNumerator
      blockNum38879 blockNum39007) (interval_step (a := 39135) (b := 39263) (c := 39391) (by decide) (by decide) fastNumerator
      blockNum39135 blockNum39263))))))) (interval_step (a := 39391) (b := 45919) (c := 51828) (by decide) (by decide) fastNumerator
      (interval_step (a := 39391) (b := 42591) (c := 45919) (by decide) (by decide) fastNumerator
      (interval_step (a := 39391) (b := 40927) (c := 42591) (by decide) (by decide) fastNumerator
      (interval_step (a := 39391) (b := 40159) (c := 40927) (by decide) (by decide) fastNumerator
      (interval_step (a := 39391) (b := 39775) (c := 40159) (by decide) (by decide) fastNumerator
      (interval_step (a := 39391) (b := 39519) (c := 39775) (by decide) (by decide) fastNumerator
      blockNum39391 (interval_step (a := 39519) (b := 39647) (c := 39775) (by decide) (by decide) fastNumerator
      blockNum39519 blockNum39647)) (interval_step (a := 39775) (b := 39903) (c := 40159) (by decide) (by decide) fastNumerator
      blockNum39775 (interval_step (a := 39903) (b := 40031) (c := 40159) (by decide) (by decide) fastNumerator
      blockNum39903 blockNum40031))) (interval_step (a := 40159) (b := 40543) (c := 40927) (by decide) (by decide) fastNumerator
      (interval_step (a := 40159) (b := 40287) (c := 40543) (by decide) (by decide) fastNumerator
      blockNum40159 (interval_step (a := 40287) (b := 40415) (c := 40543) (by decide) (by decide) fastNumerator
      blockNum40287 blockNum40415)) (interval_step (a := 40543) (b := 40671) (c := 40927) (by decide) (by decide) fastNumerator
      blockNum40543 (interval_step (a := 40671) (b := 40799) (c := 40927) (by decide) (by decide) fastNumerator
      blockNum40671 blockNum40799)))) (interval_step (a := 40927) (b := 41695) (c := 42591) (by decide) (by decide) fastNumerator
      (interval_step (a := 40927) (b := 41311) (c := 41695) (by decide) (by decide) fastNumerator
      (interval_step (a := 40927) (b := 41055) (c := 41311) (by decide) (by decide) fastNumerator
      blockNum40927 (interval_step (a := 41055) (b := 41183) (c := 41311) (by decide) (by decide) fastNumerator
      blockNum41055 blockNum41183)) (interval_step (a := 41311) (b := 41439) (c := 41695) (by decide) (by decide) fastNumerator
      blockNum41311 (interval_step (a := 41439) (b := 41567) (c := 41695) (by decide) (by decide) fastNumerator
      blockNum41439 blockNum41567))) (interval_step (a := 41695) (b := 42079) (c := 42591) (by decide) (by decide) fastNumerator
      (interval_step (a := 41695) (b := 41823) (c := 42079) (by decide) (by decide) fastNumerator
      blockNum41695 (interval_step (a := 41823) (b := 41951) (c := 42079) (by decide) (by decide) fastNumerator
      blockNum41823 blockNum41951)) (interval_step (a := 42079) (b := 42335) (c := 42591) (by decide) (by decide) fastNumerator
      (interval_step (a := 42079) (b := 42207) (c := 42335) (by decide) (by decide) fastNumerator
      blockNum42079 blockNum42207) (interval_step (a := 42335) (b := 42463) (c := 42591) (by decide) (by decide) fastNumerator
      blockNum42335 blockNum42463))))) (interval_step (a := 42591) (b := 44255) (c := 45919) (by decide) (by decide) fastNumerator
      (interval_step (a := 42591) (b := 43359) (c := 44255) (by decide) (by decide) fastNumerator
      (interval_step (a := 42591) (b := 42975) (c := 43359) (by decide) (by decide) fastNumerator
      (interval_step (a := 42591) (b := 42719) (c := 42975) (by decide) (by decide) fastNumerator
      blockNum42591 (interval_step (a := 42719) (b := 42847) (c := 42975) (by decide) (by decide) fastNumerator
      blockNum42719 blockNum42847)) (interval_step (a := 42975) (b := 43103) (c := 43359) (by decide) (by decide) fastNumerator
      blockNum42975 (interval_step (a := 43103) (b := 43231) (c := 43359) (by decide) (by decide) fastNumerator
      blockNum43103 blockNum43231))) (interval_step (a := 43359) (b := 43743) (c := 44255) (by decide) (by decide) fastNumerator
      (interval_step (a := 43359) (b := 43487) (c := 43743) (by decide) (by decide) fastNumerator
      blockNum43359 (interval_step (a := 43487) (b := 43615) (c := 43743) (by decide) (by decide) fastNumerator
      blockNum43487 blockNum43615)) (interval_step (a := 43743) (b := 43999) (c := 44255) (by decide) (by decide) fastNumerator
      (interval_step (a := 43743) (b := 43871) (c := 43999) (by decide) (by decide) fastNumerator
      blockNum43743 blockNum43871) (interval_step (a := 43999) (b := 44127) (c := 44255) (by decide) (by decide) fastNumerator
      blockNum43999 blockNum44127)))) (interval_step (a := 44255) (b := 45023) (c := 45919) (by decide) (by decide) fastNumerator
      (interval_step (a := 44255) (b := 44639) (c := 45023) (by decide) (by decide) fastNumerator
      (interval_step (a := 44255) (b := 44383) (c := 44639) (by decide) (by decide) fastNumerator
      blockNum44255 (interval_step (a := 44383) (b := 44511) (c := 44639) (by decide) (by decide) fastNumerator
      blockNum44383 blockNum44511)) (interval_step (a := 44639) (b := 44767) (c := 45023) (by decide) (by decide) fastNumerator
      blockNum44639 (interval_step (a := 44767) (b := 44895) (c := 45023) (by decide) (by decide) fastNumerator
      blockNum44767 blockNum44895))) (interval_step (a := 45023) (b := 45407) (c := 45919) (by decide) (by decide) fastNumerator
      (interval_step (a := 45023) (b := 45151) (c := 45407) (by decide) (by decide) fastNumerator
      blockNum45023 (interval_step (a := 45151) (b := 45279) (c := 45407) (by decide) (by decide) fastNumerator
      blockNum45151 blockNum45279)) (interval_step (a := 45407) (b := 45663) (c := 45919) (by decide) (by decide) fastNumerator
      (interval_step (a := 45407) (b := 45535) (c := 45663) (by decide) (by decide) fastNumerator
      blockNum45407 blockNum45535) (interval_step (a := 45663) (b := 45791) (c := 45919) (by decide) (by decide) fastNumerator
      blockNum45663 blockNum45791)))))) (interval_step (a := 45919) (b := 48948) (c := 51828) (by decide) (by decide) fastNumerator
      (interval_step (a := 45919) (b := 47284) (c := 48948) (by decide) (by decide) fastNumerator
      (interval_step (a := 45919) (b := 46643) (c := 47284) (by decide) (by decide) fastNumerator
      (interval_step (a := 45919) (b := 46303) (c := 46643) (by decide) (by decide) fastNumerator
      (interval_step (a := 45919) (b := 46047) (c := 46303) (by decide) (by decide) fastNumerator
      blockNum45919 (interval_step (a := 46047) (b := 46175) (c := 46303) (by decide) (by decide) fastNumerator
      blockNum46047 blockNum46175)) (interval_step (a := 46303) (b := 46431) (c := 46643) (by decide) (by decide) fastNumerator
      blockNum46303 (interval_step (a := 46431) (b := 46559) (c := 46643) (by decide) (by decide) fastNumerator
      blockNum46431 blockNum46559))) (interval_step (a := 46643) (b := 46900) (c := 47284) (by decide) (by decide) fastNumerator
      (interval_step (a := 46643) (b := 46644) (c := 46900) (by decide) (by decide) fastNumerator
      blockNum46643 (interval_step (a := 46644) (b := 46772) (c := 46900) (by decide) (by decide) fastNumerator
      blockNum46644 blockNum46772)) (interval_step (a := 46900) (b := 47028) (c := 47284) (by decide) (by decide) fastNumerator
      blockNum46900 (interval_step (a := 47028) (b := 47156) (c := 47284) (by decide) (by decide) fastNumerator
      blockNum47028 blockNum47156)))) (interval_step (a := 47284) (b := 48052) (c := 48948) (by decide) (by decide) fastNumerator
      (interval_step (a := 47284) (b := 47668) (c := 48052) (by decide) (by decide) fastNumerator
      (interval_step (a := 47284) (b := 47412) (c := 47668) (by decide) (by decide) fastNumerator
      blockNum47284 (interval_step (a := 47412) (b := 47540) (c := 47668) (by decide) (by decide) fastNumerator
      blockNum47412 blockNum47540)) (interval_step (a := 47668) (b := 47796) (c := 48052) (by decide) (by decide) fastNumerator
      blockNum47668 (interval_step (a := 47796) (b := 47924) (c := 48052) (by decide) (by decide) fastNumerator
      blockNum47796 blockNum47924))) (interval_step (a := 48052) (b := 48436) (c := 48948) (by decide) (by decide) fastNumerator
      (interval_step (a := 48052) (b := 48180) (c := 48436) (by decide) (by decide) fastNumerator
      blockNum48052 (interval_step (a := 48180) (b := 48308) (c := 48436) (by decide) (by decide) fastNumerator
      blockNum48180 blockNum48308)) (interval_step (a := 48436) (b := 48692) (c := 48948) (by decide) (by decide) fastNumerator
      (interval_step (a := 48436) (b := 48564) (c := 48692) (by decide) (by decide) fastNumerator
      blockNum48436 blockNum48564) (interval_step (a := 48692) (b := 48820) (c := 48948) (by decide) (by decide) fastNumerator
      blockNum48692 blockNum48820))))) (interval_step (a := 48948) (b := 50406) (c := 51828) (by decide) (by decide) fastNumerator
      (interval_step (a := 48948) (b := 49510) (c := 50406) (by decide) (by decide) fastNumerator
      (interval_step (a := 48948) (b := 49253) (c := 49510) (by decide) (by decide) fastNumerator
      (interval_step (a := 48948) (b := 49076) (c := 49253) (by decide) (by decide) fastNumerator
      blockNum48948 (interval_step (a := 49076) (b := 49204) (c := 49253) (by decide) (by decide) fastNumerator
      blockNum49076 blockNum49204)) (interval_step (a := 49253) (b := 49254) (c := 49510) (by decide) (by decide) fastNumerator
      blockNum49253 (interval_step (a := 49254) (b := 49382) (c := 49510) (by decide) (by decide) fastNumerator
      blockNum49254 blockNum49382))) (interval_step (a := 49510) (b := 49894) (c := 50406) (by decide) (by decide) fastNumerator
      (interval_step (a := 49510) (b := 49638) (c := 49894) (by decide) (by decide) fastNumerator
      blockNum49510 (interval_step (a := 49638) (b := 49766) (c := 49894) (by decide) (by decide) fastNumerator
      blockNum49638 blockNum49766)) (interval_step (a := 49894) (b := 50150) (c := 50406) (by decide) (by decide) fastNumerator
      (interval_step (a := 49894) (b := 50022) (c := 50150) (by decide) (by decide) fastNumerator
      blockNum49894 blockNum50022) (interval_step (a := 50150) (b := 50278) (c := 50406) (by decide) (by decide) fastNumerator
      blockNum50150 blockNum50278)))) (interval_step (a := 50406) (b := 51174) (c := 51828) (by decide) (by decide) fastNumerator
      (interval_step (a := 50406) (b := 50790) (c := 51174) (by decide) (by decide) fastNumerator
      (interval_step (a := 50406) (b := 50534) (c := 50790) (by decide) (by decide) fastNumerator
      blockNum50406 (interval_step (a := 50534) (b := 50662) (c := 50790) (by decide) (by decide) fastNumerator
      blockNum50534 blockNum50662)) (interval_step (a := 50790) (b := 50918) (c := 51174) (by decide) (by decide) fastNumerator
      blockNum50790 (interval_step (a := 50918) (b := 51046) (c := 51174) (by decide) (by decide) fastNumerator
      blockNum50918 blockNum51046))) (interval_step (a := 51174) (b := 51558) (c := 51828) (by decide) (by decide) fastNumerator
      (interval_step (a := 51174) (b := 51302) (c := 51558) (by decide) (by decide) fastNumerator
      blockNum51174 (interval_step (a := 51302) (b := 51430) (c := 51558) (by decide) (by decide) fastNumerator
      blockNum51302 blockNum51430)) (interval_step (a := 51558) (b := 51814) (c := 51828) (by decide) (by decide) fastNumerator
      (interval_step (a := 51558) (b := 51686) (c := 51814) (by decide) (by decide) fastNumerator
      blockNum51558 blockNum51686) (interval_step (a := 51814) (b := 51827) (c := 51828) (by decide) (by decide) fastNumerator
      blockNum51814 blockNum51827))))))))), (interval_step (a := 223) (b := 26335) (c := 51828) (by decide) (by decide) fastDenominator
      (interval_step (a := 223) (b := 13279) (c := 26335) (by decide) (by decide) fastDenominator
      (interval_step (a := 223) (b := 6751) (c := 13279) (by decide) (by decide) fastDenominator
      (interval_step (a := 223) (b := 3423) (c := 6751) (by decide) (by decide) fastDenominator
      (interval_step (a := 223) (b := 1759) (c := 3423) (by decide) (by decide) fastDenominator
      (interval_step (a := 223) (b := 991) (c := 1759) (by decide) (by decide) fastDenominator
      (interval_step (a := 223) (b := 607) (c := 991) (by decide) (by decide) fastDenominator
      (interval_step (a := 223) (b := 351) (c := 607) (by decide) (by decide) fastDenominator
      blockDen223 (interval_step (a := 351) (b := 479) (c := 607) (by decide) (by decide) fastDenominator
      blockDen351 blockDen479)) (interval_step (a := 607) (b := 735) (c := 991) (by decide) (by decide) fastDenominator
      blockDen607 (interval_step (a := 735) (b := 863) (c := 991) (by decide) (by decide) fastDenominator
      blockDen735 blockDen863))) (interval_step (a := 991) (b := 1375) (c := 1759) (by decide) (by decide) fastDenominator
      (interval_step (a := 991) (b := 1119) (c := 1375) (by decide) (by decide) fastDenominator
      blockDen991 (interval_step (a := 1119) (b := 1247) (c := 1375) (by decide) (by decide) fastDenominator
      blockDen1119 blockDen1247)) (interval_step (a := 1375) (b := 1503) (c := 1759) (by decide) (by decide) fastDenominator
      blockDen1375 (interval_step (a := 1503) (b := 1631) (c := 1759) (by decide) (by decide) fastDenominator
      blockDen1503 blockDen1631)))) (interval_step (a := 1759) (b := 2527) (c := 3423) (by decide) (by decide) fastDenominator
      (interval_step (a := 1759) (b := 2143) (c := 2527) (by decide) (by decide) fastDenominator
      (interval_step (a := 1759) (b := 1887) (c := 2143) (by decide) (by decide) fastDenominator
      blockDen1759 (interval_step (a := 1887) (b := 2015) (c := 2143) (by decide) (by decide) fastDenominator
      blockDen1887 blockDen2015)) (interval_step (a := 2143) (b := 2271) (c := 2527) (by decide) (by decide) fastDenominator
      blockDen2143 (interval_step (a := 2271) (b := 2399) (c := 2527) (by decide) (by decide) fastDenominator
      blockDen2271 blockDen2399))) (interval_step (a := 2527) (b := 2911) (c := 3423) (by decide) (by decide) fastDenominator
      (interval_step (a := 2527) (b := 2655) (c := 2911) (by decide) (by decide) fastDenominator
      blockDen2527 (interval_step (a := 2655) (b := 2783) (c := 2911) (by decide) (by decide) fastDenominator
      blockDen2655 blockDen2783)) (interval_step (a := 2911) (b := 3167) (c := 3423) (by decide) (by decide) fastDenominator
      (interval_step (a := 2911) (b := 3039) (c := 3167) (by decide) (by decide) fastDenominator
      blockDen2911 blockDen3039) (interval_step (a := 3167) (b := 3295) (c := 3423) (by decide) (by decide) fastDenominator
      blockDen3167 blockDen3295))))) (interval_step (a := 3423) (b := 5087) (c := 6751) (by decide) (by decide) fastDenominator
      (interval_step (a := 3423) (b := 4191) (c := 5087) (by decide) (by decide) fastDenominator
      (interval_step (a := 3423) (b := 3807) (c := 4191) (by decide) (by decide) fastDenominator
      (interval_step (a := 3423) (b := 3551) (c := 3807) (by decide) (by decide) fastDenominator
      blockDen3423 (interval_step (a := 3551) (b := 3679) (c := 3807) (by decide) (by decide) fastDenominator
      blockDen3551 blockDen3679)) (interval_step (a := 3807) (b := 3935) (c := 4191) (by decide) (by decide) fastDenominator
      blockDen3807 (interval_step (a := 3935) (b := 4063) (c := 4191) (by decide) (by decide) fastDenominator
      blockDen3935 blockDen4063))) (interval_step (a := 4191) (b := 4575) (c := 5087) (by decide) (by decide) fastDenominator
      (interval_step (a := 4191) (b := 4319) (c := 4575) (by decide) (by decide) fastDenominator
      blockDen4191 (interval_step (a := 4319) (b := 4447) (c := 4575) (by decide) (by decide) fastDenominator
      blockDen4319 blockDen4447)) (interval_step (a := 4575) (b := 4831) (c := 5087) (by decide) (by decide) fastDenominator
      (interval_step (a := 4575) (b := 4703) (c := 4831) (by decide) (by decide) fastDenominator
      blockDen4575 blockDen4703) (interval_step (a := 4831) (b := 4959) (c := 5087) (by decide) (by decide) fastDenominator
      blockDen4831 blockDen4959)))) (interval_step (a := 5087) (b := 5855) (c := 6751) (by decide) (by decide) fastDenominator
      (interval_step (a := 5087) (b := 5471) (c := 5855) (by decide) (by decide) fastDenominator
      (interval_step (a := 5087) (b := 5215) (c := 5471) (by decide) (by decide) fastDenominator
      blockDen5087 (interval_step (a := 5215) (b := 5343) (c := 5471) (by decide) (by decide) fastDenominator
      blockDen5215 blockDen5343)) (interval_step (a := 5471) (b := 5599) (c := 5855) (by decide) (by decide) fastDenominator
      blockDen5471 (interval_step (a := 5599) (b := 5727) (c := 5855) (by decide) (by decide) fastDenominator
      blockDen5599 blockDen5727))) (interval_step (a := 5855) (b := 6239) (c := 6751) (by decide) (by decide) fastDenominator
      (interval_step (a := 5855) (b := 5983) (c := 6239) (by decide) (by decide) fastDenominator
      blockDen5855 (interval_step (a := 5983) (b := 6111) (c := 6239) (by decide) (by decide) fastDenominator
      blockDen5983 blockDen6111)) (interval_step (a := 6239) (b := 6495) (c := 6751) (by decide) (by decide) fastDenominator
      (interval_step (a := 6239) (b := 6367) (c := 6495) (by decide) (by decide) fastDenominator
      blockDen6239 blockDen6367) (interval_step (a := 6495) (b := 6623) (c := 6751) (by decide) (by decide) fastDenominator
      blockDen6495 blockDen6623)))))) (interval_step (a := 6751) (b := 9951) (c := 13279) (by decide) (by decide) fastDenominator
      (interval_step (a := 6751) (b := 8287) (c := 9951) (by decide) (by decide) fastDenominator
      (interval_step (a := 6751) (b := 7519) (c := 8287) (by decide) (by decide) fastDenominator
      (interval_step (a := 6751) (b := 7135) (c := 7519) (by decide) (by decide) fastDenominator
      (interval_step (a := 6751) (b := 6879) (c := 7135) (by decide) (by decide) fastDenominator
      blockDen6751 (interval_step (a := 6879) (b := 7007) (c := 7135) (by decide) (by decide) fastDenominator
      blockDen6879 blockDen7007)) (interval_step (a := 7135) (b := 7263) (c := 7519) (by decide) (by decide) fastDenominator
      blockDen7135 (interval_step (a := 7263) (b := 7391) (c := 7519) (by decide) (by decide) fastDenominator
      blockDen7263 blockDen7391))) (interval_step (a := 7519) (b := 7903) (c := 8287) (by decide) (by decide) fastDenominator
      (interval_step (a := 7519) (b := 7647) (c := 7903) (by decide) (by decide) fastDenominator
      blockDen7519 (interval_step (a := 7647) (b := 7775) (c := 7903) (by decide) (by decide) fastDenominator
      blockDen7647 blockDen7775)) (interval_step (a := 7903) (b := 8031) (c := 8287) (by decide) (by decide) fastDenominator
      blockDen7903 (interval_step (a := 8031) (b := 8159) (c := 8287) (by decide) (by decide) fastDenominator
      blockDen8031 blockDen8159)))) (interval_step (a := 8287) (b := 9055) (c := 9951) (by decide) (by decide) fastDenominator
      (interval_step (a := 8287) (b := 8671) (c := 9055) (by decide) (by decide) fastDenominator
      (interval_step (a := 8287) (b := 8415) (c := 8671) (by decide) (by decide) fastDenominator
      blockDen8287 (interval_step (a := 8415) (b := 8543) (c := 8671) (by decide) (by decide) fastDenominator
      blockDen8415 blockDen8543)) (interval_step (a := 8671) (b := 8799) (c := 9055) (by decide) (by decide) fastDenominator
      blockDen8671 (interval_step (a := 8799) (b := 8927) (c := 9055) (by decide) (by decide) fastDenominator
      blockDen8799 blockDen8927))) (interval_step (a := 9055) (b := 9439) (c := 9951) (by decide) (by decide) fastDenominator
      (interval_step (a := 9055) (b := 9183) (c := 9439) (by decide) (by decide) fastDenominator
      blockDen9055 (interval_step (a := 9183) (b := 9311) (c := 9439) (by decide) (by decide) fastDenominator
      blockDen9183 blockDen9311)) (interval_step (a := 9439) (b := 9695) (c := 9951) (by decide) (by decide) fastDenominator
      (interval_step (a := 9439) (b := 9567) (c := 9695) (by decide) (by decide) fastDenominator
      blockDen9439 blockDen9567) (interval_step (a := 9695) (b := 9823) (c := 9951) (by decide) (by decide) fastDenominator
      blockDen9695 blockDen9823))))) (interval_step (a := 9951) (b := 11615) (c := 13279) (by decide) (by decide) fastDenominator
      (interval_step (a := 9951) (b := 10719) (c := 11615) (by decide) (by decide) fastDenominator
      (interval_step (a := 9951) (b := 10335) (c := 10719) (by decide) (by decide) fastDenominator
      (interval_step (a := 9951) (b := 10079) (c := 10335) (by decide) (by decide) fastDenominator
      blockDen9951 (interval_step (a := 10079) (b := 10207) (c := 10335) (by decide) (by decide) fastDenominator
      blockDen10079 blockDen10207)) (interval_step (a := 10335) (b := 10463) (c := 10719) (by decide) (by decide) fastDenominator
      blockDen10335 (interval_step (a := 10463) (b := 10591) (c := 10719) (by decide) (by decide) fastDenominator
      blockDen10463 blockDen10591))) (interval_step (a := 10719) (b := 11103) (c := 11615) (by decide) (by decide) fastDenominator
      (interval_step (a := 10719) (b := 10847) (c := 11103) (by decide) (by decide) fastDenominator
      blockDen10719 (interval_step (a := 10847) (b := 10975) (c := 11103) (by decide) (by decide) fastDenominator
      blockDen10847 blockDen10975)) (interval_step (a := 11103) (b := 11359) (c := 11615) (by decide) (by decide) fastDenominator
      (interval_step (a := 11103) (b := 11231) (c := 11359) (by decide) (by decide) fastDenominator
      blockDen11103 blockDen11231) (interval_step (a := 11359) (b := 11487) (c := 11615) (by decide) (by decide) fastDenominator
      blockDen11359 blockDen11487)))) (interval_step (a := 11615) (b := 12383) (c := 13279) (by decide) (by decide) fastDenominator
      (interval_step (a := 11615) (b := 11999) (c := 12383) (by decide) (by decide) fastDenominator
      (interval_step (a := 11615) (b := 11743) (c := 11999) (by decide) (by decide) fastDenominator
      blockDen11615 (interval_step (a := 11743) (b := 11871) (c := 11999) (by decide) (by decide) fastDenominator
      blockDen11743 blockDen11871)) (interval_step (a := 11999) (b := 12127) (c := 12383) (by decide) (by decide) fastDenominator
      blockDen11999 (interval_step (a := 12127) (b := 12255) (c := 12383) (by decide) (by decide) fastDenominator
      blockDen12127 blockDen12255))) (interval_step (a := 12383) (b := 12767) (c := 13279) (by decide) (by decide) fastDenominator
      (interval_step (a := 12383) (b := 12511) (c := 12767) (by decide) (by decide) fastDenominator
      blockDen12383 (interval_step (a := 12511) (b := 12639) (c := 12767) (by decide) (by decide) fastDenominator
      blockDen12511 blockDen12639)) (interval_step (a := 12767) (b := 13023) (c := 13279) (by decide) (by decide) fastDenominator
      (interval_step (a := 12767) (b := 12895) (c := 13023) (by decide) (by decide) fastDenominator
      blockDen12767 blockDen12895) (interval_step (a := 13023) (b := 13151) (c := 13279) (by decide) (by decide) fastDenominator
      blockDen13023 blockDen13151))))))) (interval_step (a := 13279) (b := 19807) (c := 26335) (by decide) (by decide) fastDenominator
      (interval_step (a := 13279) (b := 16479) (c := 19807) (by decide) (by decide) fastDenominator
      (interval_step (a := 13279) (b := 14815) (c := 16479) (by decide) (by decide) fastDenominator
      (interval_step (a := 13279) (b := 14047) (c := 14815) (by decide) (by decide) fastDenominator
      (interval_step (a := 13279) (b := 13663) (c := 14047) (by decide) (by decide) fastDenominator
      (interval_step (a := 13279) (b := 13407) (c := 13663) (by decide) (by decide) fastDenominator
      blockDen13279 (interval_step (a := 13407) (b := 13535) (c := 13663) (by decide) (by decide) fastDenominator
      blockDen13407 blockDen13535)) (interval_step (a := 13663) (b := 13791) (c := 14047) (by decide) (by decide) fastDenominator
      blockDen13663 (interval_step (a := 13791) (b := 13919) (c := 14047) (by decide) (by decide) fastDenominator
      blockDen13791 blockDen13919))) (interval_step (a := 14047) (b := 14431) (c := 14815) (by decide) (by decide) fastDenominator
      (interval_step (a := 14047) (b := 14175) (c := 14431) (by decide) (by decide) fastDenominator
      blockDen14047 (interval_step (a := 14175) (b := 14303) (c := 14431) (by decide) (by decide) fastDenominator
      blockDen14175 blockDen14303)) (interval_step (a := 14431) (b := 14559) (c := 14815) (by decide) (by decide) fastDenominator
      blockDen14431 (interval_step (a := 14559) (b := 14687) (c := 14815) (by decide) (by decide) fastDenominator
      blockDen14559 blockDen14687)))) (interval_step (a := 14815) (b := 15583) (c := 16479) (by decide) (by decide) fastDenominator
      (interval_step (a := 14815) (b := 15199) (c := 15583) (by decide) (by decide) fastDenominator
      (interval_step (a := 14815) (b := 14943) (c := 15199) (by decide) (by decide) fastDenominator
      blockDen14815 (interval_step (a := 14943) (b := 15071) (c := 15199) (by decide) (by decide) fastDenominator
      blockDen14943 blockDen15071)) (interval_step (a := 15199) (b := 15327) (c := 15583) (by decide) (by decide) fastDenominator
      blockDen15199 (interval_step (a := 15327) (b := 15455) (c := 15583) (by decide) (by decide) fastDenominator
      blockDen15327 blockDen15455))) (interval_step (a := 15583) (b := 15967) (c := 16479) (by decide) (by decide) fastDenominator
      (interval_step (a := 15583) (b := 15711) (c := 15967) (by decide) (by decide) fastDenominator
      blockDen15583 (interval_step (a := 15711) (b := 15839) (c := 15967) (by decide) (by decide) fastDenominator
      blockDen15711 blockDen15839)) (interval_step (a := 15967) (b := 16223) (c := 16479) (by decide) (by decide) fastDenominator
      (interval_step (a := 15967) (b := 16095) (c := 16223) (by decide) (by decide) fastDenominator
      blockDen15967 blockDen16095) (interval_step (a := 16223) (b := 16351) (c := 16479) (by decide) (by decide) fastDenominator
      blockDen16223 blockDen16351))))) (interval_step (a := 16479) (b := 18143) (c := 19807) (by decide) (by decide) fastDenominator
      (interval_step (a := 16479) (b := 17247) (c := 18143) (by decide) (by decide) fastDenominator
      (interval_step (a := 16479) (b := 16863) (c := 17247) (by decide) (by decide) fastDenominator
      (interval_step (a := 16479) (b := 16607) (c := 16863) (by decide) (by decide) fastDenominator
      blockDen16479 (interval_step (a := 16607) (b := 16735) (c := 16863) (by decide) (by decide) fastDenominator
      blockDen16607 blockDen16735)) (interval_step (a := 16863) (b := 16991) (c := 17247) (by decide) (by decide) fastDenominator
      blockDen16863 (interval_step (a := 16991) (b := 17119) (c := 17247) (by decide) (by decide) fastDenominator
      blockDen16991 blockDen17119))) (interval_step (a := 17247) (b := 17631) (c := 18143) (by decide) (by decide) fastDenominator
      (interval_step (a := 17247) (b := 17375) (c := 17631) (by decide) (by decide) fastDenominator
      blockDen17247 (interval_step (a := 17375) (b := 17503) (c := 17631) (by decide) (by decide) fastDenominator
      blockDen17375 blockDen17503)) (interval_step (a := 17631) (b := 17887) (c := 18143) (by decide) (by decide) fastDenominator
      (interval_step (a := 17631) (b := 17759) (c := 17887) (by decide) (by decide) fastDenominator
      blockDen17631 blockDen17759) (interval_step (a := 17887) (b := 18015) (c := 18143) (by decide) (by decide) fastDenominator
      blockDen17887 blockDen18015)))) (interval_step (a := 18143) (b := 18911) (c := 19807) (by decide) (by decide) fastDenominator
      (interval_step (a := 18143) (b := 18527) (c := 18911) (by decide) (by decide) fastDenominator
      (interval_step (a := 18143) (b := 18271) (c := 18527) (by decide) (by decide) fastDenominator
      blockDen18143 (interval_step (a := 18271) (b := 18399) (c := 18527) (by decide) (by decide) fastDenominator
      blockDen18271 blockDen18399)) (interval_step (a := 18527) (b := 18655) (c := 18911) (by decide) (by decide) fastDenominator
      blockDen18527 (interval_step (a := 18655) (b := 18783) (c := 18911) (by decide) (by decide) fastDenominator
      blockDen18655 blockDen18783))) (interval_step (a := 18911) (b := 19295) (c := 19807) (by decide) (by decide) fastDenominator
      (interval_step (a := 18911) (b := 19039) (c := 19295) (by decide) (by decide) fastDenominator
      blockDen18911 (interval_step (a := 19039) (b := 19167) (c := 19295) (by decide) (by decide) fastDenominator
      blockDen19039 blockDen19167)) (interval_step (a := 19295) (b := 19551) (c := 19807) (by decide) (by decide) fastDenominator
      (interval_step (a := 19295) (b := 19423) (c := 19551) (by decide) (by decide) fastDenominator
      blockDen19295 blockDen19423) (interval_step (a := 19551) (b := 19679) (c := 19807) (by decide) (by decide) fastDenominator
      blockDen19551 blockDen19679)))))) (interval_step (a := 19807) (b := 23007) (c := 26335) (by decide) (by decide) fastDenominator
      (interval_step (a := 19807) (b := 21343) (c := 23007) (by decide) (by decide) fastDenominator
      (interval_step (a := 19807) (b := 20575) (c := 21343) (by decide) (by decide) fastDenominator
      (interval_step (a := 19807) (b := 20191) (c := 20575) (by decide) (by decide) fastDenominator
      (interval_step (a := 19807) (b := 19935) (c := 20191) (by decide) (by decide) fastDenominator
      blockDen19807 (interval_step (a := 19935) (b := 20063) (c := 20191) (by decide) (by decide) fastDenominator
      blockDen19935 blockDen20063)) (interval_step (a := 20191) (b := 20319) (c := 20575) (by decide) (by decide) fastDenominator
      blockDen20191 (interval_step (a := 20319) (b := 20447) (c := 20575) (by decide) (by decide) fastDenominator
      blockDen20319 blockDen20447))) (interval_step (a := 20575) (b := 20959) (c := 21343) (by decide) (by decide) fastDenominator
      (interval_step (a := 20575) (b := 20703) (c := 20959) (by decide) (by decide) fastDenominator
      blockDen20575 (interval_step (a := 20703) (b := 20831) (c := 20959) (by decide) (by decide) fastDenominator
      blockDen20703 blockDen20831)) (interval_step (a := 20959) (b := 21087) (c := 21343) (by decide) (by decide) fastDenominator
      blockDen20959 (interval_step (a := 21087) (b := 21215) (c := 21343) (by decide) (by decide) fastDenominator
      blockDen21087 blockDen21215)))) (interval_step (a := 21343) (b := 22111) (c := 23007) (by decide) (by decide) fastDenominator
      (interval_step (a := 21343) (b := 21727) (c := 22111) (by decide) (by decide) fastDenominator
      (interval_step (a := 21343) (b := 21471) (c := 21727) (by decide) (by decide) fastDenominator
      blockDen21343 (interval_step (a := 21471) (b := 21599) (c := 21727) (by decide) (by decide) fastDenominator
      blockDen21471 blockDen21599)) (interval_step (a := 21727) (b := 21855) (c := 22111) (by decide) (by decide) fastDenominator
      blockDen21727 (interval_step (a := 21855) (b := 21983) (c := 22111) (by decide) (by decide) fastDenominator
      blockDen21855 blockDen21983))) (interval_step (a := 22111) (b := 22495) (c := 23007) (by decide) (by decide) fastDenominator
      (interval_step (a := 22111) (b := 22239) (c := 22495) (by decide) (by decide) fastDenominator
      blockDen22111 (interval_step (a := 22239) (b := 22367) (c := 22495) (by decide) (by decide) fastDenominator
      blockDen22239 blockDen22367)) (interval_step (a := 22495) (b := 22751) (c := 23007) (by decide) (by decide) fastDenominator
      (interval_step (a := 22495) (b := 22623) (c := 22751) (by decide) (by decide) fastDenominator
      blockDen22495 blockDen22623) (interval_step (a := 22751) (b := 22879) (c := 23007) (by decide) (by decide) fastDenominator
      blockDen22751 blockDen22879))))) (interval_step (a := 23007) (b := 24671) (c := 26335) (by decide) (by decide) fastDenominator
      (interval_step (a := 23007) (b := 23775) (c := 24671) (by decide) (by decide) fastDenominator
      (interval_step (a := 23007) (b := 23391) (c := 23775) (by decide) (by decide) fastDenominator
      (interval_step (a := 23007) (b := 23135) (c := 23391) (by decide) (by decide) fastDenominator
      blockDen23007 (interval_step (a := 23135) (b := 23263) (c := 23391) (by decide) (by decide) fastDenominator
      blockDen23135 blockDen23263)) (interval_step (a := 23391) (b := 23519) (c := 23775) (by decide) (by decide) fastDenominator
      blockDen23391 (interval_step (a := 23519) (b := 23647) (c := 23775) (by decide) (by decide) fastDenominator
      blockDen23519 blockDen23647))) (interval_step (a := 23775) (b := 24159) (c := 24671) (by decide) (by decide) fastDenominator
      (interval_step (a := 23775) (b := 23903) (c := 24159) (by decide) (by decide) fastDenominator
      blockDen23775 (interval_step (a := 23903) (b := 24031) (c := 24159) (by decide) (by decide) fastDenominator
      blockDen23903 blockDen24031)) (interval_step (a := 24159) (b := 24415) (c := 24671) (by decide) (by decide) fastDenominator
      (interval_step (a := 24159) (b := 24287) (c := 24415) (by decide) (by decide) fastDenominator
      blockDen24159 blockDen24287) (interval_step (a := 24415) (b := 24543) (c := 24671) (by decide) (by decide) fastDenominator
      blockDen24415 blockDen24543)))) (interval_step (a := 24671) (b := 25439) (c := 26335) (by decide) (by decide) fastDenominator
      (interval_step (a := 24671) (b := 25055) (c := 25439) (by decide) (by decide) fastDenominator
      (interval_step (a := 24671) (b := 24799) (c := 25055) (by decide) (by decide) fastDenominator
      blockDen24671 (interval_step (a := 24799) (b := 24927) (c := 25055) (by decide) (by decide) fastDenominator
      blockDen24799 blockDen24927)) (interval_step (a := 25055) (b := 25183) (c := 25439) (by decide) (by decide) fastDenominator
      blockDen25055 (interval_step (a := 25183) (b := 25311) (c := 25439) (by decide) (by decide) fastDenominator
      blockDen25183 blockDen25311))) (interval_step (a := 25439) (b := 25823) (c := 26335) (by decide) (by decide) fastDenominator
      (interval_step (a := 25439) (b := 25567) (c := 25823) (by decide) (by decide) fastDenominator
      blockDen25439 (interval_step (a := 25567) (b := 25695) (c := 25823) (by decide) (by decide) fastDenominator
      blockDen25567 blockDen25695)) (interval_step (a := 25823) (b := 26079) (c := 26335) (by decide) (by decide) fastDenominator
      (interval_step (a := 25823) (b := 25951) (c := 26079) (by decide) (by decide) fastDenominator
      blockDen25823 blockDen25951) (interval_step (a := 26079) (b := 26207) (c := 26335) (by decide) (by decide) fastDenominator
      blockDen26079 blockDen26207)))))))) (interval_step (a := 26335) (b := 39391) (c := 51828) (by decide) (by decide) fastDenominator
      (interval_step (a := 26335) (b := 32863) (c := 39391) (by decide) (by decide) fastDenominator
      (interval_step (a := 26335) (b := 29535) (c := 32863) (by decide) (by decide) fastDenominator
      (interval_step (a := 26335) (b := 27871) (c := 29535) (by decide) (by decide) fastDenominator
      (interval_step (a := 26335) (b := 27103) (c := 27871) (by decide) (by decide) fastDenominator
      (interval_step (a := 26335) (b := 26719) (c := 27103) (by decide) (by decide) fastDenominator
      (interval_step (a := 26335) (b := 26463) (c := 26719) (by decide) (by decide) fastDenominator
      blockDen26335 (interval_step (a := 26463) (b := 26591) (c := 26719) (by decide) (by decide) fastDenominator
      blockDen26463 blockDen26591)) (interval_step (a := 26719) (b := 26847) (c := 27103) (by decide) (by decide) fastDenominator
      blockDen26719 (interval_step (a := 26847) (b := 26975) (c := 27103) (by decide) (by decide) fastDenominator
      blockDen26847 blockDen26975))) (interval_step (a := 27103) (b := 27487) (c := 27871) (by decide) (by decide) fastDenominator
      (interval_step (a := 27103) (b := 27231) (c := 27487) (by decide) (by decide) fastDenominator
      blockDen27103 (interval_step (a := 27231) (b := 27359) (c := 27487) (by decide) (by decide) fastDenominator
      blockDen27231 blockDen27359)) (interval_step (a := 27487) (b := 27615) (c := 27871) (by decide) (by decide) fastDenominator
      blockDen27487 (interval_step (a := 27615) (b := 27743) (c := 27871) (by decide) (by decide) fastDenominator
      blockDen27615 blockDen27743)))) (interval_step (a := 27871) (b := 28639) (c := 29535) (by decide) (by decide) fastDenominator
      (interval_step (a := 27871) (b := 28255) (c := 28639) (by decide) (by decide) fastDenominator
      (interval_step (a := 27871) (b := 27999) (c := 28255) (by decide) (by decide) fastDenominator
      blockDen27871 (interval_step (a := 27999) (b := 28127) (c := 28255) (by decide) (by decide) fastDenominator
      blockDen27999 blockDen28127)) (interval_step (a := 28255) (b := 28383) (c := 28639) (by decide) (by decide) fastDenominator
      blockDen28255 (interval_step (a := 28383) (b := 28511) (c := 28639) (by decide) (by decide) fastDenominator
      blockDen28383 blockDen28511))) (interval_step (a := 28639) (b := 29023) (c := 29535) (by decide) (by decide) fastDenominator
      (interval_step (a := 28639) (b := 28767) (c := 29023) (by decide) (by decide) fastDenominator
      blockDen28639 (interval_step (a := 28767) (b := 28895) (c := 29023) (by decide) (by decide) fastDenominator
      blockDen28767 blockDen28895)) (interval_step (a := 29023) (b := 29279) (c := 29535) (by decide) (by decide) fastDenominator
      (interval_step (a := 29023) (b := 29151) (c := 29279) (by decide) (by decide) fastDenominator
      blockDen29023 blockDen29151) (interval_step (a := 29279) (b := 29407) (c := 29535) (by decide) (by decide) fastDenominator
      blockDen29279 blockDen29407))))) (interval_step (a := 29535) (b := 31199) (c := 32863) (by decide) (by decide) fastDenominator
      (interval_step (a := 29535) (b := 30303) (c := 31199) (by decide) (by decide) fastDenominator
      (interval_step (a := 29535) (b := 29919) (c := 30303) (by decide) (by decide) fastDenominator
      (interval_step (a := 29535) (b := 29663) (c := 29919) (by decide) (by decide) fastDenominator
      blockDen29535 (interval_step (a := 29663) (b := 29791) (c := 29919) (by decide) (by decide) fastDenominator
      blockDen29663 blockDen29791)) (interval_step (a := 29919) (b := 30047) (c := 30303) (by decide) (by decide) fastDenominator
      blockDen29919 (interval_step (a := 30047) (b := 30175) (c := 30303) (by decide) (by decide) fastDenominator
      blockDen30047 blockDen30175))) (interval_step (a := 30303) (b := 30687) (c := 31199) (by decide) (by decide) fastDenominator
      (interval_step (a := 30303) (b := 30431) (c := 30687) (by decide) (by decide) fastDenominator
      blockDen30303 (interval_step (a := 30431) (b := 30559) (c := 30687) (by decide) (by decide) fastDenominator
      blockDen30431 blockDen30559)) (interval_step (a := 30687) (b := 30943) (c := 31199) (by decide) (by decide) fastDenominator
      (interval_step (a := 30687) (b := 30815) (c := 30943) (by decide) (by decide) fastDenominator
      blockDen30687 blockDen30815) (interval_step (a := 30943) (b := 31071) (c := 31199) (by decide) (by decide) fastDenominator
      blockDen30943 blockDen31071)))) (interval_step (a := 31199) (b := 31967) (c := 32863) (by decide) (by decide) fastDenominator
      (interval_step (a := 31199) (b := 31583) (c := 31967) (by decide) (by decide) fastDenominator
      (interval_step (a := 31199) (b := 31327) (c := 31583) (by decide) (by decide) fastDenominator
      blockDen31199 (interval_step (a := 31327) (b := 31455) (c := 31583) (by decide) (by decide) fastDenominator
      blockDen31327 blockDen31455)) (interval_step (a := 31583) (b := 31711) (c := 31967) (by decide) (by decide) fastDenominator
      blockDen31583 (interval_step (a := 31711) (b := 31839) (c := 31967) (by decide) (by decide) fastDenominator
      blockDen31711 blockDen31839))) (interval_step (a := 31967) (b := 32351) (c := 32863) (by decide) (by decide) fastDenominator
      (interval_step (a := 31967) (b := 32095) (c := 32351) (by decide) (by decide) fastDenominator
      blockDen31967 (interval_step (a := 32095) (b := 32223) (c := 32351) (by decide) (by decide) fastDenominator
      blockDen32095 blockDen32223)) (interval_step (a := 32351) (b := 32607) (c := 32863) (by decide) (by decide) fastDenominator
      (interval_step (a := 32351) (b := 32479) (c := 32607) (by decide) (by decide) fastDenominator
      blockDen32351 blockDen32479) (interval_step (a := 32607) (b := 32735) (c := 32863) (by decide) (by decide) fastDenominator
      blockDen32607 blockDen32735)))))) (interval_step (a := 32863) (b := 36063) (c := 39391) (by decide) (by decide) fastDenominator
      (interval_step (a := 32863) (b := 34399) (c := 36063) (by decide) (by decide) fastDenominator
      (interval_step (a := 32863) (b := 33631) (c := 34399) (by decide) (by decide) fastDenominator
      (interval_step (a := 32863) (b := 33247) (c := 33631) (by decide) (by decide) fastDenominator
      (interval_step (a := 32863) (b := 32991) (c := 33247) (by decide) (by decide) fastDenominator
      blockDen32863 (interval_step (a := 32991) (b := 33119) (c := 33247) (by decide) (by decide) fastDenominator
      blockDen32991 blockDen33119)) (interval_step (a := 33247) (b := 33375) (c := 33631) (by decide) (by decide) fastDenominator
      blockDen33247 (interval_step (a := 33375) (b := 33503) (c := 33631) (by decide) (by decide) fastDenominator
      blockDen33375 blockDen33503))) (interval_step (a := 33631) (b := 34015) (c := 34399) (by decide) (by decide) fastDenominator
      (interval_step (a := 33631) (b := 33759) (c := 34015) (by decide) (by decide) fastDenominator
      blockDen33631 (interval_step (a := 33759) (b := 33887) (c := 34015) (by decide) (by decide) fastDenominator
      blockDen33759 blockDen33887)) (interval_step (a := 34015) (b := 34143) (c := 34399) (by decide) (by decide) fastDenominator
      blockDen34015 (interval_step (a := 34143) (b := 34271) (c := 34399) (by decide) (by decide) fastDenominator
      blockDen34143 blockDen34271)))) (interval_step (a := 34399) (b := 35167) (c := 36063) (by decide) (by decide) fastDenominator
      (interval_step (a := 34399) (b := 34783) (c := 35167) (by decide) (by decide) fastDenominator
      (interval_step (a := 34399) (b := 34527) (c := 34783) (by decide) (by decide) fastDenominator
      blockDen34399 (interval_step (a := 34527) (b := 34655) (c := 34783) (by decide) (by decide) fastDenominator
      blockDen34527 blockDen34655)) (interval_step (a := 34783) (b := 34911) (c := 35167) (by decide) (by decide) fastDenominator
      blockDen34783 (interval_step (a := 34911) (b := 35039) (c := 35167) (by decide) (by decide) fastDenominator
      blockDen34911 blockDen35039))) (interval_step (a := 35167) (b := 35551) (c := 36063) (by decide) (by decide) fastDenominator
      (interval_step (a := 35167) (b := 35295) (c := 35551) (by decide) (by decide) fastDenominator
      blockDen35167 (interval_step (a := 35295) (b := 35423) (c := 35551) (by decide) (by decide) fastDenominator
      blockDen35295 blockDen35423)) (interval_step (a := 35551) (b := 35807) (c := 36063) (by decide) (by decide) fastDenominator
      (interval_step (a := 35551) (b := 35679) (c := 35807) (by decide) (by decide) fastDenominator
      blockDen35551 blockDen35679) (interval_step (a := 35807) (b := 35935) (c := 36063) (by decide) (by decide) fastDenominator
      blockDen35807 blockDen35935))))) (interval_step (a := 36063) (b := 37727) (c := 39391) (by decide) (by decide) fastDenominator
      (interval_step (a := 36063) (b := 36831) (c := 37727) (by decide) (by decide) fastDenominator
      (interval_step (a := 36063) (b := 36447) (c := 36831) (by decide) (by decide) fastDenominator
      (interval_step (a := 36063) (b := 36191) (c := 36447) (by decide) (by decide) fastDenominator
      blockDen36063 (interval_step (a := 36191) (b := 36319) (c := 36447) (by decide) (by decide) fastDenominator
      blockDen36191 blockDen36319)) (interval_step (a := 36447) (b := 36575) (c := 36831) (by decide) (by decide) fastDenominator
      blockDen36447 (interval_step (a := 36575) (b := 36703) (c := 36831) (by decide) (by decide) fastDenominator
      blockDen36575 blockDen36703))) (interval_step (a := 36831) (b := 37215) (c := 37727) (by decide) (by decide) fastDenominator
      (interval_step (a := 36831) (b := 36959) (c := 37215) (by decide) (by decide) fastDenominator
      blockDen36831 (interval_step (a := 36959) (b := 37087) (c := 37215) (by decide) (by decide) fastDenominator
      blockDen36959 blockDen37087)) (interval_step (a := 37215) (b := 37471) (c := 37727) (by decide) (by decide) fastDenominator
      (interval_step (a := 37215) (b := 37343) (c := 37471) (by decide) (by decide) fastDenominator
      blockDen37215 blockDen37343) (interval_step (a := 37471) (b := 37599) (c := 37727) (by decide) (by decide) fastDenominator
      blockDen37471 blockDen37599)))) (interval_step (a := 37727) (b := 38495) (c := 39391) (by decide) (by decide) fastDenominator
      (interval_step (a := 37727) (b := 38111) (c := 38495) (by decide) (by decide) fastDenominator
      (interval_step (a := 37727) (b := 37855) (c := 38111) (by decide) (by decide) fastDenominator
      blockDen37727 (interval_step (a := 37855) (b := 37983) (c := 38111) (by decide) (by decide) fastDenominator
      blockDen37855 blockDen37983)) (interval_step (a := 38111) (b := 38239) (c := 38495) (by decide) (by decide) fastDenominator
      blockDen38111 (interval_step (a := 38239) (b := 38367) (c := 38495) (by decide) (by decide) fastDenominator
      blockDen38239 blockDen38367))) (interval_step (a := 38495) (b := 38879) (c := 39391) (by decide) (by decide) fastDenominator
      (interval_step (a := 38495) (b := 38623) (c := 38879) (by decide) (by decide) fastDenominator
      blockDen38495 (interval_step (a := 38623) (b := 38751) (c := 38879) (by decide) (by decide) fastDenominator
      blockDen38623 blockDen38751)) (interval_step (a := 38879) (b := 39135) (c := 39391) (by decide) (by decide) fastDenominator
      (interval_step (a := 38879) (b := 39007) (c := 39135) (by decide) (by decide) fastDenominator
      blockDen38879 blockDen39007) (interval_step (a := 39135) (b := 39263) (c := 39391) (by decide) (by decide) fastDenominator
      blockDen39135 blockDen39263))))))) (interval_step (a := 39391) (b := 45919) (c := 51828) (by decide) (by decide) fastDenominator
      (interval_step (a := 39391) (b := 42591) (c := 45919) (by decide) (by decide) fastDenominator
      (interval_step (a := 39391) (b := 40927) (c := 42591) (by decide) (by decide) fastDenominator
      (interval_step (a := 39391) (b := 40159) (c := 40927) (by decide) (by decide) fastDenominator
      (interval_step (a := 39391) (b := 39775) (c := 40159) (by decide) (by decide) fastDenominator
      (interval_step (a := 39391) (b := 39519) (c := 39775) (by decide) (by decide) fastDenominator
      blockDen39391 (interval_step (a := 39519) (b := 39647) (c := 39775) (by decide) (by decide) fastDenominator
      blockDen39519 blockDen39647)) (interval_step (a := 39775) (b := 39903) (c := 40159) (by decide) (by decide) fastDenominator
      blockDen39775 (interval_step (a := 39903) (b := 40031) (c := 40159) (by decide) (by decide) fastDenominator
      blockDen39903 blockDen40031))) (interval_step (a := 40159) (b := 40543) (c := 40927) (by decide) (by decide) fastDenominator
      (interval_step (a := 40159) (b := 40287) (c := 40543) (by decide) (by decide) fastDenominator
      blockDen40159 (interval_step (a := 40287) (b := 40415) (c := 40543) (by decide) (by decide) fastDenominator
      blockDen40287 blockDen40415)) (interval_step (a := 40543) (b := 40671) (c := 40927) (by decide) (by decide) fastDenominator
      blockDen40543 (interval_step (a := 40671) (b := 40799) (c := 40927) (by decide) (by decide) fastDenominator
      blockDen40671 blockDen40799)))) (interval_step (a := 40927) (b := 41695) (c := 42591) (by decide) (by decide) fastDenominator
      (interval_step (a := 40927) (b := 41311) (c := 41695) (by decide) (by decide) fastDenominator
      (interval_step (a := 40927) (b := 41055) (c := 41311) (by decide) (by decide) fastDenominator
      blockDen40927 (interval_step (a := 41055) (b := 41183) (c := 41311) (by decide) (by decide) fastDenominator
      blockDen41055 blockDen41183)) (interval_step (a := 41311) (b := 41439) (c := 41695) (by decide) (by decide) fastDenominator
      blockDen41311 (interval_step (a := 41439) (b := 41567) (c := 41695) (by decide) (by decide) fastDenominator
      blockDen41439 blockDen41567))) (interval_step (a := 41695) (b := 42079) (c := 42591) (by decide) (by decide) fastDenominator
      (interval_step (a := 41695) (b := 41823) (c := 42079) (by decide) (by decide) fastDenominator
      blockDen41695 (interval_step (a := 41823) (b := 41951) (c := 42079) (by decide) (by decide) fastDenominator
      blockDen41823 blockDen41951)) (interval_step (a := 42079) (b := 42335) (c := 42591) (by decide) (by decide) fastDenominator
      (interval_step (a := 42079) (b := 42207) (c := 42335) (by decide) (by decide) fastDenominator
      blockDen42079 blockDen42207) (interval_step (a := 42335) (b := 42463) (c := 42591) (by decide) (by decide) fastDenominator
      blockDen42335 blockDen42463))))) (interval_step (a := 42591) (b := 44255) (c := 45919) (by decide) (by decide) fastDenominator
      (interval_step (a := 42591) (b := 43359) (c := 44255) (by decide) (by decide) fastDenominator
      (interval_step (a := 42591) (b := 42975) (c := 43359) (by decide) (by decide) fastDenominator
      (interval_step (a := 42591) (b := 42719) (c := 42975) (by decide) (by decide) fastDenominator
      blockDen42591 (interval_step (a := 42719) (b := 42847) (c := 42975) (by decide) (by decide) fastDenominator
      blockDen42719 blockDen42847)) (interval_step (a := 42975) (b := 43103) (c := 43359) (by decide) (by decide) fastDenominator
      blockDen42975 (interval_step (a := 43103) (b := 43231) (c := 43359) (by decide) (by decide) fastDenominator
      blockDen43103 blockDen43231))) (interval_step (a := 43359) (b := 43743) (c := 44255) (by decide) (by decide) fastDenominator
      (interval_step (a := 43359) (b := 43487) (c := 43743) (by decide) (by decide) fastDenominator
      blockDen43359 (interval_step (a := 43487) (b := 43615) (c := 43743) (by decide) (by decide) fastDenominator
      blockDen43487 blockDen43615)) (interval_step (a := 43743) (b := 43999) (c := 44255) (by decide) (by decide) fastDenominator
      (interval_step (a := 43743) (b := 43871) (c := 43999) (by decide) (by decide) fastDenominator
      blockDen43743 blockDen43871) (interval_step (a := 43999) (b := 44127) (c := 44255) (by decide) (by decide) fastDenominator
      blockDen43999 blockDen44127)))) (interval_step (a := 44255) (b := 45023) (c := 45919) (by decide) (by decide) fastDenominator
      (interval_step (a := 44255) (b := 44639) (c := 45023) (by decide) (by decide) fastDenominator
      (interval_step (a := 44255) (b := 44383) (c := 44639) (by decide) (by decide) fastDenominator
      blockDen44255 (interval_step (a := 44383) (b := 44511) (c := 44639) (by decide) (by decide) fastDenominator
      blockDen44383 blockDen44511)) (interval_step (a := 44639) (b := 44767) (c := 45023) (by decide) (by decide) fastDenominator
      blockDen44639 (interval_step (a := 44767) (b := 44895) (c := 45023) (by decide) (by decide) fastDenominator
      blockDen44767 blockDen44895))) (interval_step (a := 45023) (b := 45407) (c := 45919) (by decide) (by decide) fastDenominator
      (interval_step (a := 45023) (b := 45151) (c := 45407) (by decide) (by decide) fastDenominator
      blockDen45023 (interval_step (a := 45151) (b := 45279) (c := 45407) (by decide) (by decide) fastDenominator
      blockDen45151 blockDen45279)) (interval_step (a := 45407) (b := 45663) (c := 45919) (by decide) (by decide) fastDenominator
      (interval_step (a := 45407) (b := 45535) (c := 45663) (by decide) (by decide) fastDenominator
      blockDen45407 blockDen45535) (interval_step (a := 45663) (b := 45791) (c := 45919) (by decide) (by decide) fastDenominator
      blockDen45663 blockDen45791)))))) (interval_step (a := 45919) (b := 48948) (c := 51828) (by decide) (by decide) fastDenominator
      (interval_step (a := 45919) (b := 47284) (c := 48948) (by decide) (by decide) fastDenominator
      (interval_step (a := 45919) (b := 46643) (c := 47284) (by decide) (by decide) fastDenominator
      (interval_step (a := 45919) (b := 46303) (c := 46643) (by decide) (by decide) fastDenominator
      (interval_step (a := 45919) (b := 46047) (c := 46303) (by decide) (by decide) fastDenominator
      blockDen45919 (interval_step (a := 46047) (b := 46175) (c := 46303) (by decide) (by decide) fastDenominator
      blockDen46047 blockDen46175)) (interval_step (a := 46303) (b := 46431) (c := 46643) (by decide) (by decide) fastDenominator
      blockDen46303 (interval_step (a := 46431) (b := 46559) (c := 46643) (by decide) (by decide) fastDenominator
      blockDen46431 blockDen46559))) (interval_step (a := 46643) (b := 46900) (c := 47284) (by decide) (by decide) fastDenominator
      (interval_step (a := 46643) (b := 46644) (c := 46900) (by decide) (by decide) fastDenominator
      blockDen46643 (interval_step (a := 46644) (b := 46772) (c := 46900) (by decide) (by decide) fastDenominator
      blockDen46644 blockDen46772)) (interval_step (a := 46900) (b := 47028) (c := 47284) (by decide) (by decide) fastDenominator
      blockDen46900 (interval_step (a := 47028) (b := 47156) (c := 47284) (by decide) (by decide) fastDenominator
      blockDen47028 blockDen47156)))) (interval_step (a := 47284) (b := 48052) (c := 48948) (by decide) (by decide) fastDenominator
      (interval_step (a := 47284) (b := 47668) (c := 48052) (by decide) (by decide) fastDenominator
      (interval_step (a := 47284) (b := 47412) (c := 47668) (by decide) (by decide) fastDenominator
      blockDen47284 (interval_step (a := 47412) (b := 47540) (c := 47668) (by decide) (by decide) fastDenominator
      blockDen47412 blockDen47540)) (interval_step (a := 47668) (b := 47796) (c := 48052) (by decide) (by decide) fastDenominator
      blockDen47668 (interval_step (a := 47796) (b := 47924) (c := 48052) (by decide) (by decide) fastDenominator
      blockDen47796 blockDen47924))) (interval_step (a := 48052) (b := 48436) (c := 48948) (by decide) (by decide) fastDenominator
      (interval_step (a := 48052) (b := 48180) (c := 48436) (by decide) (by decide) fastDenominator
      blockDen48052 (interval_step (a := 48180) (b := 48308) (c := 48436) (by decide) (by decide) fastDenominator
      blockDen48180 blockDen48308)) (interval_step (a := 48436) (b := 48692) (c := 48948) (by decide) (by decide) fastDenominator
      (interval_step (a := 48436) (b := 48564) (c := 48692) (by decide) (by decide) fastDenominator
      blockDen48436 blockDen48564) (interval_step (a := 48692) (b := 48820) (c := 48948) (by decide) (by decide) fastDenominator
      blockDen48692 blockDen48820))))) (interval_step (a := 48948) (b := 50406) (c := 51828) (by decide) (by decide) fastDenominator
      (interval_step (a := 48948) (b := 49510) (c := 50406) (by decide) (by decide) fastDenominator
      (interval_step (a := 48948) (b := 49253) (c := 49510) (by decide) (by decide) fastDenominator
      (interval_step (a := 48948) (b := 49076) (c := 49253) (by decide) (by decide) fastDenominator
      blockDen48948 (interval_step (a := 49076) (b := 49204) (c := 49253) (by decide) (by decide) fastDenominator
      blockDen49076 blockDen49204)) (interval_step (a := 49253) (b := 49254) (c := 49510) (by decide) (by decide) fastDenominator
      blockDen49253 (interval_step (a := 49254) (b := 49382) (c := 49510) (by decide) (by decide) fastDenominator
      blockDen49254 blockDen49382))) (interval_step (a := 49510) (b := 49894) (c := 50406) (by decide) (by decide) fastDenominator
      (interval_step (a := 49510) (b := 49638) (c := 49894) (by decide) (by decide) fastDenominator
      blockDen49510 (interval_step (a := 49638) (b := 49766) (c := 49894) (by decide) (by decide) fastDenominator
      blockDen49638 blockDen49766)) (interval_step (a := 49894) (b := 50150) (c := 50406) (by decide) (by decide) fastDenominator
      (interval_step (a := 49894) (b := 50022) (c := 50150) (by decide) (by decide) fastDenominator
      blockDen49894 blockDen50022) (interval_step (a := 50150) (b := 50278) (c := 50406) (by decide) (by decide) fastDenominator
      blockDen50150 blockDen50278)))) (interval_step (a := 50406) (b := 51174) (c := 51828) (by decide) (by decide) fastDenominator
      (interval_step (a := 50406) (b := 50790) (c := 51174) (by decide) (by decide) fastDenominator
      (interval_step (a := 50406) (b := 50534) (c := 50790) (by decide) (by decide) fastDenominator
      blockDen50406 (interval_step (a := 50534) (b := 50662) (c := 50790) (by decide) (by decide) fastDenominator
      blockDen50534 blockDen50662)) (interval_step (a := 50790) (b := 50918) (c := 51174) (by decide) (by decide) fastDenominator
      blockDen50790 (interval_step (a := 50918) (b := 51046) (c := 51174) (by decide) (by decide) fastDenominator
      blockDen50918 blockDen51046))) (interval_step (a := 51174) (b := 51558) (c := 51828) (by decide) (by decide) fastDenominator
      (interval_step (a := 51174) (b := 51302) (c := 51558) (by decide) (by decide) fastDenominator
      blockDen51174 (interval_step (a := 51302) (b := 51430) (c := 51558) (by decide) (by decide) fastDenominator
      blockDen51302 blockDen51430)) (interval_step (a := 51558) (b := 51814) (c := 51828) (by decide) (by decide) fastDenominator
      (interval_step (a := 51558) (b := 51686) (c := 51814) (by decide) (by decide) fastDenominator
      blockDen51558 blockDen51686) (interval_step (a := 51814) (b := 51827) (c := 51828) (by decide) (by decide) fastDenominator
      blockDen51814 blockDen51827)))))))))]
  decide +kernel

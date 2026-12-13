import NortonProduct47_5016

open scoped BigOperators

theorem product_check_48_5254 : productFrom 48 5254 < 2 := by
  rw [prime_segment (a := 223) (b := 51827) (by decide) prime_count_223 prime_count_51827,
    scaled_product]
  have hd : (0 : ℚ) < ↑(∏ p ∈ Finset.Ico 223 51827, denominatorAt p) := by
    exact_mod_cast denominator_pos 223 51827
  apply (div_lt_iff₀ hd).mpr
  suffices hx : (∏ p ∈ Finset.Ico 223 51827, numeratorAt p) < 2 * (∏ p ∈ Finset.Ico 223 51827, denominatorAt p) by exact_mod_cast hx
  rw [numerator_fast 223 51827 (by decide), denominator_fast 223 51827 (by decide),
    (interval_step (a := 223) (b := 26207) (c := 51827) (by decide) (by decide) fastNumerator
      (interval_step (a := 223) (b := 13151) (c := 26207) (by decide) (by decide) fastNumerator
      (interval_step (a := 223) (b := 6623) (c := 13151) (by decide) (by decide) fastNumerator
      (interval_step (a := 223) (b := 3423) (c := 6623) (by decide) (by decide) fastNumerator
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
      blockNum3167 blockNum3295))))) (interval_step (a := 3423) (b := 4959) (c := 6623) (by decide) (by decide) fastNumerator
      (interval_step (a := 3423) (b := 4191) (c := 4959) (by decide) (by decide) fastNumerator
      (interval_step (a := 3423) (b := 3807) (c := 4191) (by decide) (by decide) fastNumerator
      (interval_step (a := 3423) (b := 3551) (c := 3807) (by decide) (by decide) fastNumerator
      blockNum3423 (interval_step (a := 3551) (b := 3679) (c := 3807) (by decide) (by decide) fastNumerator
      blockNum3551 blockNum3679)) (interval_step (a := 3807) (b := 3935) (c := 4191) (by decide) (by decide) fastNumerator
      blockNum3807 (interval_step (a := 3935) (b := 4063) (c := 4191) (by decide) (by decide) fastNumerator
      blockNum3935 blockNum4063))) (interval_step (a := 4191) (b := 4575) (c := 4959) (by decide) (by decide) fastNumerator
      (interval_step (a := 4191) (b := 4319) (c := 4575) (by decide) (by decide) fastNumerator
      blockNum4191 (interval_step (a := 4319) (b := 4447) (c := 4575) (by decide) (by decide) fastNumerator
      blockNum4319 blockNum4447)) (interval_step (a := 4575) (b := 4703) (c := 4959) (by decide) (by decide) fastNumerator
      blockNum4575 (interval_step (a := 4703) (b := 4831) (c := 4959) (by decide) (by decide) fastNumerator
      blockNum4703 blockNum4831)))) (interval_step (a := 4959) (b := 5727) (c := 6623) (by decide) (by decide) fastNumerator
      (interval_step (a := 4959) (b := 5343) (c := 5727) (by decide) (by decide) fastNumerator
      (interval_step (a := 4959) (b := 5087) (c := 5343) (by decide) (by decide) fastNumerator
      blockNum4959 (interval_step (a := 5087) (b := 5215) (c := 5343) (by decide) (by decide) fastNumerator
      blockNum5087 blockNum5215)) (interval_step (a := 5343) (b := 5471) (c := 5727) (by decide) (by decide) fastNumerator
      blockNum5343 (interval_step (a := 5471) (b := 5599) (c := 5727) (by decide) (by decide) fastNumerator
      blockNum5471 blockNum5599))) (interval_step (a := 5727) (b := 6111) (c := 6623) (by decide) (by decide) fastNumerator
      (interval_step (a := 5727) (b := 5855) (c := 6111) (by decide) (by decide) fastNumerator
      blockNum5727 (interval_step (a := 5855) (b := 5983) (c := 6111) (by decide) (by decide) fastNumerator
      blockNum5855 blockNum5983)) (interval_step (a := 6111) (b := 6367) (c := 6623) (by decide) (by decide) fastNumerator
      (interval_step (a := 6111) (b := 6239) (c := 6367) (by decide) (by decide) fastNumerator
      blockNum6111 blockNum6239) (interval_step (a := 6367) (b := 6495) (c := 6623) (by decide) (by decide) fastNumerator
      blockNum6367 blockNum6495)))))) (interval_step (a := 6623) (b := 9823) (c := 13151) (by decide) (by decide) fastNumerator
      (interval_step (a := 6623) (b := 8159) (c := 9823) (by decide) (by decide) fastNumerator
      (interval_step (a := 6623) (b := 7391) (c := 8159) (by decide) (by decide) fastNumerator
      (interval_step (a := 6623) (b := 7007) (c := 7391) (by decide) (by decide) fastNumerator
      (interval_step (a := 6623) (b := 6751) (c := 7007) (by decide) (by decide) fastNumerator
      blockNum6623 (interval_step (a := 6751) (b := 6879) (c := 7007) (by decide) (by decide) fastNumerator
      blockNum6751 blockNum6879)) (interval_step (a := 7007) (b := 7135) (c := 7391) (by decide) (by decide) fastNumerator
      blockNum7007 (interval_step (a := 7135) (b := 7263) (c := 7391) (by decide) (by decide) fastNumerator
      blockNum7135 blockNum7263))) (interval_step (a := 7391) (b := 7775) (c := 8159) (by decide) (by decide) fastNumerator
      (interval_step (a := 7391) (b := 7519) (c := 7775) (by decide) (by decide) fastNumerator
      blockNum7391 (interval_step (a := 7519) (b := 7647) (c := 7775) (by decide) (by decide) fastNumerator
      blockNum7519 blockNum7647)) (interval_step (a := 7775) (b := 7903) (c := 8159) (by decide) (by decide) fastNumerator
      blockNum7775 (interval_step (a := 7903) (b := 8031) (c := 8159) (by decide) (by decide) fastNumerator
      blockNum7903 blockNum8031)))) (interval_step (a := 8159) (b := 8927) (c := 9823) (by decide) (by decide) fastNumerator
      (interval_step (a := 8159) (b := 8543) (c := 8927) (by decide) (by decide) fastNumerator
      (interval_step (a := 8159) (b := 8287) (c := 8543) (by decide) (by decide) fastNumerator
      blockNum8159 (interval_step (a := 8287) (b := 8415) (c := 8543) (by decide) (by decide) fastNumerator
      blockNum8287 blockNum8415)) (interval_step (a := 8543) (b := 8671) (c := 8927) (by decide) (by decide) fastNumerator
      blockNum8543 (interval_step (a := 8671) (b := 8799) (c := 8927) (by decide) (by decide) fastNumerator
      blockNum8671 blockNum8799))) (interval_step (a := 8927) (b := 9311) (c := 9823) (by decide) (by decide) fastNumerator
      (interval_step (a := 8927) (b := 9055) (c := 9311) (by decide) (by decide) fastNumerator
      blockNum8927 (interval_step (a := 9055) (b := 9183) (c := 9311) (by decide) (by decide) fastNumerator
      blockNum9055 blockNum9183)) (interval_step (a := 9311) (b := 9567) (c := 9823) (by decide) (by decide) fastNumerator
      (interval_step (a := 9311) (b := 9439) (c := 9567) (by decide) (by decide) fastNumerator
      blockNum9311 blockNum9439) (interval_step (a := 9567) (b := 9695) (c := 9823) (by decide) (by decide) fastNumerator
      blockNum9567 blockNum9695))))) (interval_step (a := 9823) (b := 11487) (c := 13151) (by decide) (by decide) fastNumerator
      (interval_step (a := 9823) (b := 10591) (c := 11487) (by decide) (by decide) fastNumerator
      (interval_step (a := 9823) (b := 10207) (c := 10591) (by decide) (by decide) fastNumerator
      (interval_step (a := 9823) (b := 9951) (c := 10207) (by decide) (by decide) fastNumerator
      blockNum9823 (interval_step (a := 9951) (b := 10079) (c := 10207) (by decide) (by decide) fastNumerator
      blockNum9951 blockNum10079)) (interval_step (a := 10207) (b := 10335) (c := 10591) (by decide) (by decide) fastNumerator
      blockNum10207 (interval_step (a := 10335) (b := 10463) (c := 10591) (by decide) (by decide) fastNumerator
      blockNum10335 blockNum10463))) (interval_step (a := 10591) (b := 10975) (c := 11487) (by decide) (by decide) fastNumerator
      (interval_step (a := 10591) (b := 10719) (c := 10975) (by decide) (by decide) fastNumerator
      blockNum10591 (interval_step (a := 10719) (b := 10847) (c := 10975) (by decide) (by decide) fastNumerator
      blockNum10719 blockNum10847)) (interval_step (a := 10975) (b := 11231) (c := 11487) (by decide) (by decide) fastNumerator
      (interval_step (a := 10975) (b := 11103) (c := 11231) (by decide) (by decide) fastNumerator
      blockNum10975 blockNum11103) (interval_step (a := 11231) (b := 11359) (c := 11487) (by decide) (by decide) fastNumerator
      blockNum11231 blockNum11359)))) (interval_step (a := 11487) (b := 12255) (c := 13151) (by decide) (by decide) fastNumerator
      (interval_step (a := 11487) (b := 11871) (c := 12255) (by decide) (by decide) fastNumerator
      (interval_step (a := 11487) (b := 11615) (c := 11871) (by decide) (by decide) fastNumerator
      blockNum11487 (interval_step (a := 11615) (b := 11743) (c := 11871) (by decide) (by decide) fastNumerator
      blockNum11615 blockNum11743)) (interval_step (a := 11871) (b := 11999) (c := 12255) (by decide) (by decide) fastNumerator
      blockNum11871 (interval_step (a := 11999) (b := 12127) (c := 12255) (by decide) (by decide) fastNumerator
      blockNum11999 blockNum12127))) (interval_step (a := 12255) (b := 12639) (c := 13151) (by decide) (by decide) fastNumerator
      (interval_step (a := 12255) (b := 12383) (c := 12639) (by decide) (by decide) fastNumerator
      blockNum12255 (interval_step (a := 12383) (b := 12511) (c := 12639) (by decide) (by decide) fastNumerator
      blockNum12383 blockNum12511)) (interval_step (a := 12639) (b := 12895) (c := 13151) (by decide) (by decide) fastNumerator
      (interval_step (a := 12639) (b := 12767) (c := 12895) (by decide) (by decide) fastNumerator
      blockNum12639 blockNum12767) (interval_step (a := 12895) (b := 13023) (c := 13151) (by decide) (by decide) fastNumerator
      blockNum12895 blockNum13023))))))) (interval_step (a := 13151) (b := 19679) (c := 26207) (by decide) (by decide) fastNumerator
      (interval_step (a := 13151) (b := 16351) (c := 19679) (by decide) (by decide) fastNumerator
      (interval_step (a := 13151) (b := 14687) (c := 16351) (by decide) (by decide) fastNumerator
      (interval_step (a := 13151) (b := 13919) (c := 14687) (by decide) (by decide) fastNumerator
      (interval_step (a := 13151) (b := 13535) (c := 13919) (by decide) (by decide) fastNumerator
      (interval_step (a := 13151) (b := 13279) (c := 13535) (by decide) (by decide) fastNumerator
      blockNum13151 (interval_step (a := 13279) (b := 13407) (c := 13535) (by decide) (by decide) fastNumerator
      blockNum13279 blockNum13407)) (interval_step (a := 13535) (b := 13663) (c := 13919) (by decide) (by decide) fastNumerator
      blockNum13535 (interval_step (a := 13663) (b := 13791) (c := 13919) (by decide) (by decide) fastNumerator
      blockNum13663 blockNum13791))) (interval_step (a := 13919) (b := 14303) (c := 14687) (by decide) (by decide) fastNumerator
      (interval_step (a := 13919) (b := 14047) (c := 14303) (by decide) (by decide) fastNumerator
      blockNum13919 (interval_step (a := 14047) (b := 14175) (c := 14303) (by decide) (by decide) fastNumerator
      blockNum14047 blockNum14175)) (interval_step (a := 14303) (b := 14431) (c := 14687) (by decide) (by decide) fastNumerator
      blockNum14303 (interval_step (a := 14431) (b := 14559) (c := 14687) (by decide) (by decide) fastNumerator
      blockNum14431 blockNum14559)))) (interval_step (a := 14687) (b := 15455) (c := 16351) (by decide) (by decide) fastNumerator
      (interval_step (a := 14687) (b := 15071) (c := 15455) (by decide) (by decide) fastNumerator
      (interval_step (a := 14687) (b := 14815) (c := 15071) (by decide) (by decide) fastNumerator
      blockNum14687 (interval_step (a := 14815) (b := 14943) (c := 15071) (by decide) (by decide) fastNumerator
      blockNum14815 blockNum14943)) (interval_step (a := 15071) (b := 15199) (c := 15455) (by decide) (by decide) fastNumerator
      blockNum15071 (interval_step (a := 15199) (b := 15327) (c := 15455) (by decide) (by decide) fastNumerator
      blockNum15199 blockNum15327))) (interval_step (a := 15455) (b := 15839) (c := 16351) (by decide) (by decide) fastNumerator
      (interval_step (a := 15455) (b := 15583) (c := 15839) (by decide) (by decide) fastNumerator
      blockNum15455 (interval_step (a := 15583) (b := 15711) (c := 15839) (by decide) (by decide) fastNumerator
      blockNum15583 blockNum15711)) (interval_step (a := 15839) (b := 16095) (c := 16351) (by decide) (by decide) fastNumerator
      (interval_step (a := 15839) (b := 15967) (c := 16095) (by decide) (by decide) fastNumerator
      blockNum15839 blockNum15967) (interval_step (a := 16095) (b := 16223) (c := 16351) (by decide) (by decide) fastNumerator
      blockNum16095 blockNum16223))))) (interval_step (a := 16351) (b := 18015) (c := 19679) (by decide) (by decide) fastNumerator
      (interval_step (a := 16351) (b := 17119) (c := 18015) (by decide) (by decide) fastNumerator
      (interval_step (a := 16351) (b := 16735) (c := 17119) (by decide) (by decide) fastNumerator
      (interval_step (a := 16351) (b := 16479) (c := 16735) (by decide) (by decide) fastNumerator
      blockNum16351 (interval_step (a := 16479) (b := 16607) (c := 16735) (by decide) (by decide) fastNumerator
      blockNum16479 blockNum16607)) (interval_step (a := 16735) (b := 16863) (c := 17119) (by decide) (by decide) fastNumerator
      blockNum16735 (interval_step (a := 16863) (b := 16991) (c := 17119) (by decide) (by decide) fastNumerator
      blockNum16863 blockNum16991))) (interval_step (a := 17119) (b := 17503) (c := 18015) (by decide) (by decide) fastNumerator
      (interval_step (a := 17119) (b := 17247) (c := 17503) (by decide) (by decide) fastNumerator
      blockNum17119 (interval_step (a := 17247) (b := 17375) (c := 17503) (by decide) (by decide) fastNumerator
      blockNum17247 blockNum17375)) (interval_step (a := 17503) (b := 17759) (c := 18015) (by decide) (by decide) fastNumerator
      (interval_step (a := 17503) (b := 17631) (c := 17759) (by decide) (by decide) fastNumerator
      blockNum17503 blockNum17631) (interval_step (a := 17759) (b := 17887) (c := 18015) (by decide) (by decide) fastNumerator
      blockNum17759 blockNum17887)))) (interval_step (a := 18015) (b := 18783) (c := 19679) (by decide) (by decide) fastNumerator
      (interval_step (a := 18015) (b := 18399) (c := 18783) (by decide) (by decide) fastNumerator
      (interval_step (a := 18015) (b := 18143) (c := 18399) (by decide) (by decide) fastNumerator
      blockNum18015 (interval_step (a := 18143) (b := 18271) (c := 18399) (by decide) (by decide) fastNumerator
      blockNum18143 blockNum18271)) (interval_step (a := 18399) (b := 18527) (c := 18783) (by decide) (by decide) fastNumerator
      blockNum18399 (interval_step (a := 18527) (b := 18655) (c := 18783) (by decide) (by decide) fastNumerator
      blockNum18527 blockNum18655))) (interval_step (a := 18783) (b := 19167) (c := 19679) (by decide) (by decide) fastNumerator
      (interval_step (a := 18783) (b := 18911) (c := 19167) (by decide) (by decide) fastNumerator
      blockNum18783 (interval_step (a := 18911) (b := 19039) (c := 19167) (by decide) (by decide) fastNumerator
      blockNum18911 blockNum19039)) (interval_step (a := 19167) (b := 19423) (c := 19679) (by decide) (by decide) fastNumerator
      (interval_step (a := 19167) (b := 19295) (c := 19423) (by decide) (by decide) fastNumerator
      blockNum19167 blockNum19295) (interval_step (a := 19423) (b := 19551) (c := 19679) (by decide) (by decide) fastNumerator
      blockNum19423 blockNum19551)))))) (interval_step (a := 19679) (b := 22879) (c := 26207) (by decide) (by decide) fastNumerator
      (interval_step (a := 19679) (b := 21215) (c := 22879) (by decide) (by decide) fastNumerator
      (interval_step (a := 19679) (b := 20447) (c := 21215) (by decide) (by decide) fastNumerator
      (interval_step (a := 19679) (b := 20063) (c := 20447) (by decide) (by decide) fastNumerator
      (interval_step (a := 19679) (b := 19807) (c := 20063) (by decide) (by decide) fastNumerator
      blockNum19679 (interval_step (a := 19807) (b := 19935) (c := 20063) (by decide) (by decide) fastNumerator
      blockNum19807 blockNum19935)) (interval_step (a := 20063) (b := 20191) (c := 20447) (by decide) (by decide) fastNumerator
      blockNum20063 (interval_step (a := 20191) (b := 20319) (c := 20447) (by decide) (by decide) fastNumerator
      blockNum20191 blockNum20319))) (interval_step (a := 20447) (b := 20831) (c := 21215) (by decide) (by decide) fastNumerator
      (interval_step (a := 20447) (b := 20575) (c := 20831) (by decide) (by decide) fastNumerator
      blockNum20447 (interval_step (a := 20575) (b := 20703) (c := 20831) (by decide) (by decide) fastNumerator
      blockNum20575 blockNum20703)) (interval_step (a := 20831) (b := 20959) (c := 21215) (by decide) (by decide) fastNumerator
      blockNum20831 (interval_step (a := 20959) (b := 21087) (c := 21215) (by decide) (by decide) fastNumerator
      blockNum20959 blockNum21087)))) (interval_step (a := 21215) (b := 21983) (c := 22879) (by decide) (by decide) fastNumerator
      (interval_step (a := 21215) (b := 21599) (c := 21983) (by decide) (by decide) fastNumerator
      (interval_step (a := 21215) (b := 21343) (c := 21599) (by decide) (by decide) fastNumerator
      blockNum21215 (interval_step (a := 21343) (b := 21471) (c := 21599) (by decide) (by decide) fastNumerator
      blockNum21343 blockNum21471)) (interval_step (a := 21599) (b := 21727) (c := 21983) (by decide) (by decide) fastNumerator
      blockNum21599 (interval_step (a := 21727) (b := 21855) (c := 21983) (by decide) (by decide) fastNumerator
      blockNum21727 blockNum21855))) (interval_step (a := 21983) (b := 22367) (c := 22879) (by decide) (by decide) fastNumerator
      (interval_step (a := 21983) (b := 22111) (c := 22367) (by decide) (by decide) fastNumerator
      blockNum21983 (interval_step (a := 22111) (b := 22239) (c := 22367) (by decide) (by decide) fastNumerator
      blockNum22111 blockNum22239)) (interval_step (a := 22367) (b := 22623) (c := 22879) (by decide) (by decide) fastNumerator
      (interval_step (a := 22367) (b := 22495) (c := 22623) (by decide) (by decide) fastNumerator
      blockNum22367 blockNum22495) (interval_step (a := 22623) (b := 22751) (c := 22879) (by decide) (by decide) fastNumerator
      blockNum22623 blockNum22751))))) (interval_step (a := 22879) (b := 24543) (c := 26207) (by decide) (by decide) fastNumerator
      (interval_step (a := 22879) (b := 23647) (c := 24543) (by decide) (by decide) fastNumerator
      (interval_step (a := 22879) (b := 23263) (c := 23647) (by decide) (by decide) fastNumerator
      (interval_step (a := 22879) (b := 23007) (c := 23263) (by decide) (by decide) fastNumerator
      blockNum22879 (interval_step (a := 23007) (b := 23135) (c := 23263) (by decide) (by decide) fastNumerator
      blockNum23007 blockNum23135)) (interval_step (a := 23263) (b := 23391) (c := 23647) (by decide) (by decide) fastNumerator
      blockNum23263 (interval_step (a := 23391) (b := 23519) (c := 23647) (by decide) (by decide) fastNumerator
      blockNum23391 blockNum23519))) (interval_step (a := 23647) (b := 24031) (c := 24543) (by decide) (by decide) fastNumerator
      (interval_step (a := 23647) (b := 23775) (c := 24031) (by decide) (by decide) fastNumerator
      blockNum23647 (interval_step (a := 23775) (b := 23903) (c := 24031) (by decide) (by decide) fastNumerator
      blockNum23775 blockNum23903)) (interval_step (a := 24031) (b := 24287) (c := 24543) (by decide) (by decide) fastNumerator
      (interval_step (a := 24031) (b := 24159) (c := 24287) (by decide) (by decide) fastNumerator
      blockNum24031 blockNum24159) (interval_step (a := 24287) (b := 24415) (c := 24543) (by decide) (by decide) fastNumerator
      blockNum24287 blockNum24415)))) (interval_step (a := 24543) (b := 25311) (c := 26207) (by decide) (by decide) fastNumerator
      (interval_step (a := 24543) (b := 24927) (c := 25311) (by decide) (by decide) fastNumerator
      (interval_step (a := 24543) (b := 24671) (c := 24927) (by decide) (by decide) fastNumerator
      blockNum24543 (interval_step (a := 24671) (b := 24799) (c := 24927) (by decide) (by decide) fastNumerator
      blockNum24671 blockNum24799)) (interval_step (a := 24927) (b := 25055) (c := 25311) (by decide) (by decide) fastNumerator
      blockNum24927 (interval_step (a := 25055) (b := 25183) (c := 25311) (by decide) (by decide) fastNumerator
      blockNum25055 blockNum25183))) (interval_step (a := 25311) (b := 25695) (c := 26207) (by decide) (by decide) fastNumerator
      (interval_step (a := 25311) (b := 25439) (c := 25695) (by decide) (by decide) fastNumerator
      blockNum25311 (interval_step (a := 25439) (b := 25567) (c := 25695) (by decide) (by decide) fastNumerator
      blockNum25439 blockNum25567)) (interval_step (a := 25695) (b := 25951) (c := 26207) (by decide) (by decide) fastNumerator
      (interval_step (a := 25695) (b := 25823) (c := 25951) (by decide) (by decide) fastNumerator
      blockNum25695 blockNum25823) (interval_step (a := 25951) (b := 26079) (c := 26207) (by decide) (by decide) fastNumerator
      blockNum25951 blockNum26079)))))))) (interval_step (a := 26207) (b := 39263) (c := 51827) (by decide) (by decide) fastNumerator
      (interval_step (a := 26207) (b := 32735) (c := 39263) (by decide) (by decide) fastNumerator
      (interval_step (a := 26207) (b := 29407) (c := 32735) (by decide) (by decide) fastNumerator
      (interval_step (a := 26207) (b := 27743) (c := 29407) (by decide) (by decide) fastNumerator
      (interval_step (a := 26207) (b := 26975) (c := 27743) (by decide) (by decide) fastNumerator
      (interval_step (a := 26207) (b := 26591) (c := 26975) (by decide) (by decide) fastNumerator
      (interval_step (a := 26207) (b := 26335) (c := 26591) (by decide) (by decide) fastNumerator
      blockNum26207 (interval_step (a := 26335) (b := 26463) (c := 26591) (by decide) (by decide) fastNumerator
      blockNum26335 blockNum26463)) (interval_step (a := 26591) (b := 26719) (c := 26975) (by decide) (by decide) fastNumerator
      blockNum26591 (interval_step (a := 26719) (b := 26847) (c := 26975) (by decide) (by decide) fastNumerator
      blockNum26719 blockNum26847))) (interval_step (a := 26975) (b := 27359) (c := 27743) (by decide) (by decide) fastNumerator
      (interval_step (a := 26975) (b := 27103) (c := 27359) (by decide) (by decide) fastNumerator
      blockNum26975 (interval_step (a := 27103) (b := 27231) (c := 27359) (by decide) (by decide) fastNumerator
      blockNum27103 blockNum27231)) (interval_step (a := 27359) (b := 27487) (c := 27743) (by decide) (by decide) fastNumerator
      blockNum27359 (interval_step (a := 27487) (b := 27615) (c := 27743) (by decide) (by decide) fastNumerator
      blockNum27487 blockNum27615)))) (interval_step (a := 27743) (b := 28511) (c := 29407) (by decide) (by decide) fastNumerator
      (interval_step (a := 27743) (b := 28127) (c := 28511) (by decide) (by decide) fastNumerator
      (interval_step (a := 27743) (b := 27871) (c := 28127) (by decide) (by decide) fastNumerator
      blockNum27743 (interval_step (a := 27871) (b := 27999) (c := 28127) (by decide) (by decide) fastNumerator
      blockNum27871 blockNum27999)) (interval_step (a := 28127) (b := 28255) (c := 28511) (by decide) (by decide) fastNumerator
      blockNum28127 (interval_step (a := 28255) (b := 28383) (c := 28511) (by decide) (by decide) fastNumerator
      blockNum28255 blockNum28383))) (interval_step (a := 28511) (b := 28895) (c := 29407) (by decide) (by decide) fastNumerator
      (interval_step (a := 28511) (b := 28639) (c := 28895) (by decide) (by decide) fastNumerator
      blockNum28511 (interval_step (a := 28639) (b := 28767) (c := 28895) (by decide) (by decide) fastNumerator
      blockNum28639 blockNum28767)) (interval_step (a := 28895) (b := 29151) (c := 29407) (by decide) (by decide) fastNumerator
      (interval_step (a := 28895) (b := 29023) (c := 29151) (by decide) (by decide) fastNumerator
      blockNum28895 blockNum29023) (interval_step (a := 29151) (b := 29279) (c := 29407) (by decide) (by decide) fastNumerator
      blockNum29151 blockNum29279))))) (interval_step (a := 29407) (b := 31071) (c := 32735) (by decide) (by decide) fastNumerator
      (interval_step (a := 29407) (b := 30175) (c := 31071) (by decide) (by decide) fastNumerator
      (interval_step (a := 29407) (b := 29791) (c := 30175) (by decide) (by decide) fastNumerator
      (interval_step (a := 29407) (b := 29535) (c := 29791) (by decide) (by decide) fastNumerator
      blockNum29407 (interval_step (a := 29535) (b := 29663) (c := 29791) (by decide) (by decide) fastNumerator
      blockNum29535 blockNum29663)) (interval_step (a := 29791) (b := 29919) (c := 30175) (by decide) (by decide) fastNumerator
      blockNum29791 (interval_step (a := 29919) (b := 30047) (c := 30175) (by decide) (by decide) fastNumerator
      blockNum29919 blockNum30047))) (interval_step (a := 30175) (b := 30559) (c := 31071) (by decide) (by decide) fastNumerator
      (interval_step (a := 30175) (b := 30303) (c := 30559) (by decide) (by decide) fastNumerator
      blockNum30175 (interval_step (a := 30303) (b := 30431) (c := 30559) (by decide) (by decide) fastNumerator
      blockNum30303 blockNum30431)) (interval_step (a := 30559) (b := 30815) (c := 31071) (by decide) (by decide) fastNumerator
      (interval_step (a := 30559) (b := 30687) (c := 30815) (by decide) (by decide) fastNumerator
      blockNum30559 blockNum30687) (interval_step (a := 30815) (b := 30943) (c := 31071) (by decide) (by decide) fastNumerator
      blockNum30815 blockNum30943)))) (interval_step (a := 31071) (b := 31839) (c := 32735) (by decide) (by decide) fastNumerator
      (interval_step (a := 31071) (b := 31455) (c := 31839) (by decide) (by decide) fastNumerator
      (interval_step (a := 31071) (b := 31199) (c := 31455) (by decide) (by decide) fastNumerator
      blockNum31071 (interval_step (a := 31199) (b := 31327) (c := 31455) (by decide) (by decide) fastNumerator
      blockNum31199 blockNum31327)) (interval_step (a := 31455) (b := 31583) (c := 31839) (by decide) (by decide) fastNumerator
      blockNum31455 (interval_step (a := 31583) (b := 31711) (c := 31839) (by decide) (by decide) fastNumerator
      blockNum31583 blockNum31711))) (interval_step (a := 31839) (b := 32223) (c := 32735) (by decide) (by decide) fastNumerator
      (interval_step (a := 31839) (b := 31967) (c := 32223) (by decide) (by decide) fastNumerator
      blockNum31839 (interval_step (a := 31967) (b := 32095) (c := 32223) (by decide) (by decide) fastNumerator
      blockNum31967 blockNum32095)) (interval_step (a := 32223) (b := 32479) (c := 32735) (by decide) (by decide) fastNumerator
      (interval_step (a := 32223) (b := 32351) (c := 32479) (by decide) (by decide) fastNumerator
      blockNum32223 blockNum32351) (interval_step (a := 32479) (b := 32607) (c := 32735) (by decide) (by decide) fastNumerator
      blockNum32479 blockNum32607)))))) (interval_step (a := 32735) (b := 35935) (c := 39263) (by decide) (by decide) fastNumerator
      (interval_step (a := 32735) (b := 34271) (c := 35935) (by decide) (by decide) fastNumerator
      (interval_step (a := 32735) (b := 33503) (c := 34271) (by decide) (by decide) fastNumerator
      (interval_step (a := 32735) (b := 33119) (c := 33503) (by decide) (by decide) fastNumerator
      (interval_step (a := 32735) (b := 32863) (c := 33119) (by decide) (by decide) fastNumerator
      blockNum32735 (interval_step (a := 32863) (b := 32991) (c := 33119) (by decide) (by decide) fastNumerator
      blockNum32863 blockNum32991)) (interval_step (a := 33119) (b := 33247) (c := 33503) (by decide) (by decide) fastNumerator
      blockNum33119 (interval_step (a := 33247) (b := 33375) (c := 33503) (by decide) (by decide) fastNumerator
      blockNum33247 blockNum33375))) (interval_step (a := 33503) (b := 33887) (c := 34271) (by decide) (by decide) fastNumerator
      (interval_step (a := 33503) (b := 33631) (c := 33887) (by decide) (by decide) fastNumerator
      blockNum33503 (interval_step (a := 33631) (b := 33759) (c := 33887) (by decide) (by decide) fastNumerator
      blockNum33631 blockNum33759)) (interval_step (a := 33887) (b := 34015) (c := 34271) (by decide) (by decide) fastNumerator
      blockNum33887 (interval_step (a := 34015) (b := 34143) (c := 34271) (by decide) (by decide) fastNumerator
      blockNum34015 blockNum34143)))) (interval_step (a := 34271) (b := 35039) (c := 35935) (by decide) (by decide) fastNumerator
      (interval_step (a := 34271) (b := 34655) (c := 35039) (by decide) (by decide) fastNumerator
      (interval_step (a := 34271) (b := 34399) (c := 34655) (by decide) (by decide) fastNumerator
      blockNum34271 (interval_step (a := 34399) (b := 34527) (c := 34655) (by decide) (by decide) fastNumerator
      blockNum34399 blockNum34527)) (interval_step (a := 34655) (b := 34783) (c := 35039) (by decide) (by decide) fastNumerator
      blockNum34655 (interval_step (a := 34783) (b := 34911) (c := 35039) (by decide) (by decide) fastNumerator
      blockNum34783 blockNum34911))) (interval_step (a := 35039) (b := 35423) (c := 35935) (by decide) (by decide) fastNumerator
      (interval_step (a := 35039) (b := 35167) (c := 35423) (by decide) (by decide) fastNumerator
      blockNum35039 (interval_step (a := 35167) (b := 35295) (c := 35423) (by decide) (by decide) fastNumerator
      blockNum35167 blockNum35295)) (interval_step (a := 35423) (b := 35679) (c := 35935) (by decide) (by decide) fastNumerator
      (interval_step (a := 35423) (b := 35551) (c := 35679) (by decide) (by decide) fastNumerator
      blockNum35423 blockNum35551) (interval_step (a := 35679) (b := 35807) (c := 35935) (by decide) (by decide) fastNumerator
      blockNum35679 blockNum35807))))) (interval_step (a := 35935) (b := 37599) (c := 39263) (by decide) (by decide) fastNumerator
      (interval_step (a := 35935) (b := 36703) (c := 37599) (by decide) (by decide) fastNumerator
      (interval_step (a := 35935) (b := 36319) (c := 36703) (by decide) (by decide) fastNumerator
      (interval_step (a := 35935) (b := 36063) (c := 36319) (by decide) (by decide) fastNumerator
      blockNum35935 (interval_step (a := 36063) (b := 36191) (c := 36319) (by decide) (by decide) fastNumerator
      blockNum36063 blockNum36191)) (interval_step (a := 36319) (b := 36447) (c := 36703) (by decide) (by decide) fastNumerator
      blockNum36319 (interval_step (a := 36447) (b := 36575) (c := 36703) (by decide) (by decide) fastNumerator
      blockNum36447 blockNum36575))) (interval_step (a := 36703) (b := 37087) (c := 37599) (by decide) (by decide) fastNumerator
      (interval_step (a := 36703) (b := 36831) (c := 37087) (by decide) (by decide) fastNumerator
      blockNum36703 (interval_step (a := 36831) (b := 36959) (c := 37087) (by decide) (by decide) fastNumerator
      blockNum36831 blockNum36959)) (interval_step (a := 37087) (b := 37343) (c := 37599) (by decide) (by decide) fastNumerator
      (interval_step (a := 37087) (b := 37215) (c := 37343) (by decide) (by decide) fastNumerator
      blockNum37087 blockNum37215) (interval_step (a := 37343) (b := 37471) (c := 37599) (by decide) (by decide) fastNumerator
      blockNum37343 blockNum37471)))) (interval_step (a := 37599) (b := 38367) (c := 39263) (by decide) (by decide) fastNumerator
      (interval_step (a := 37599) (b := 37983) (c := 38367) (by decide) (by decide) fastNumerator
      (interval_step (a := 37599) (b := 37727) (c := 37983) (by decide) (by decide) fastNumerator
      blockNum37599 (interval_step (a := 37727) (b := 37855) (c := 37983) (by decide) (by decide) fastNumerator
      blockNum37727 blockNum37855)) (interval_step (a := 37983) (b := 38111) (c := 38367) (by decide) (by decide) fastNumerator
      blockNum37983 (interval_step (a := 38111) (b := 38239) (c := 38367) (by decide) (by decide) fastNumerator
      blockNum38111 blockNum38239))) (interval_step (a := 38367) (b := 38751) (c := 39263) (by decide) (by decide) fastNumerator
      (interval_step (a := 38367) (b := 38495) (c := 38751) (by decide) (by decide) fastNumerator
      blockNum38367 (interval_step (a := 38495) (b := 38623) (c := 38751) (by decide) (by decide) fastNumerator
      blockNum38495 blockNum38623)) (interval_step (a := 38751) (b := 39007) (c := 39263) (by decide) (by decide) fastNumerator
      (interval_step (a := 38751) (b := 38879) (c := 39007) (by decide) (by decide) fastNumerator
      blockNum38751 blockNum38879) (interval_step (a := 39007) (b := 39135) (c := 39263) (by decide) (by decide) fastNumerator
      blockNum39007 blockNum39135))))))) (interval_step (a := 39263) (b := 45791) (c := 51827) (by decide) (by decide) fastNumerator
      (interval_step (a := 39263) (b := 42463) (c := 45791) (by decide) (by decide) fastNumerator
      (interval_step (a := 39263) (b := 40799) (c := 42463) (by decide) (by decide) fastNumerator
      (interval_step (a := 39263) (b := 40031) (c := 40799) (by decide) (by decide) fastNumerator
      (interval_step (a := 39263) (b := 39647) (c := 40031) (by decide) (by decide) fastNumerator
      (interval_step (a := 39263) (b := 39391) (c := 39647) (by decide) (by decide) fastNumerator
      blockNum39263 (interval_step (a := 39391) (b := 39519) (c := 39647) (by decide) (by decide) fastNumerator
      blockNum39391 blockNum39519)) (interval_step (a := 39647) (b := 39775) (c := 40031) (by decide) (by decide) fastNumerator
      blockNum39647 (interval_step (a := 39775) (b := 39903) (c := 40031) (by decide) (by decide) fastNumerator
      blockNum39775 blockNum39903))) (interval_step (a := 40031) (b := 40415) (c := 40799) (by decide) (by decide) fastNumerator
      (interval_step (a := 40031) (b := 40159) (c := 40415) (by decide) (by decide) fastNumerator
      blockNum40031 (interval_step (a := 40159) (b := 40287) (c := 40415) (by decide) (by decide) fastNumerator
      blockNum40159 blockNum40287)) (interval_step (a := 40415) (b := 40543) (c := 40799) (by decide) (by decide) fastNumerator
      blockNum40415 (interval_step (a := 40543) (b := 40671) (c := 40799) (by decide) (by decide) fastNumerator
      blockNum40543 blockNum40671)))) (interval_step (a := 40799) (b := 41567) (c := 42463) (by decide) (by decide) fastNumerator
      (interval_step (a := 40799) (b := 41183) (c := 41567) (by decide) (by decide) fastNumerator
      (interval_step (a := 40799) (b := 40927) (c := 41183) (by decide) (by decide) fastNumerator
      blockNum40799 (interval_step (a := 40927) (b := 41055) (c := 41183) (by decide) (by decide) fastNumerator
      blockNum40927 blockNum41055)) (interval_step (a := 41183) (b := 41311) (c := 41567) (by decide) (by decide) fastNumerator
      blockNum41183 (interval_step (a := 41311) (b := 41439) (c := 41567) (by decide) (by decide) fastNumerator
      blockNum41311 blockNum41439))) (interval_step (a := 41567) (b := 41951) (c := 42463) (by decide) (by decide) fastNumerator
      (interval_step (a := 41567) (b := 41695) (c := 41951) (by decide) (by decide) fastNumerator
      blockNum41567 (interval_step (a := 41695) (b := 41823) (c := 41951) (by decide) (by decide) fastNumerator
      blockNum41695 blockNum41823)) (interval_step (a := 41951) (b := 42207) (c := 42463) (by decide) (by decide) fastNumerator
      (interval_step (a := 41951) (b := 42079) (c := 42207) (by decide) (by decide) fastNumerator
      blockNum41951 blockNum42079) (interval_step (a := 42207) (b := 42335) (c := 42463) (by decide) (by decide) fastNumerator
      blockNum42207 blockNum42335))))) (interval_step (a := 42463) (b := 44127) (c := 45791) (by decide) (by decide) fastNumerator
      (interval_step (a := 42463) (b := 43231) (c := 44127) (by decide) (by decide) fastNumerator
      (interval_step (a := 42463) (b := 42847) (c := 43231) (by decide) (by decide) fastNumerator
      (interval_step (a := 42463) (b := 42591) (c := 42847) (by decide) (by decide) fastNumerator
      blockNum42463 (interval_step (a := 42591) (b := 42719) (c := 42847) (by decide) (by decide) fastNumerator
      blockNum42591 blockNum42719)) (interval_step (a := 42847) (b := 42975) (c := 43231) (by decide) (by decide) fastNumerator
      blockNum42847 (interval_step (a := 42975) (b := 43103) (c := 43231) (by decide) (by decide) fastNumerator
      blockNum42975 blockNum43103))) (interval_step (a := 43231) (b := 43615) (c := 44127) (by decide) (by decide) fastNumerator
      (interval_step (a := 43231) (b := 43359) (c := 43615) (by decide) (by decide) fastNumerator
      blockNum43231 (interval_step (a := 43359) (b := 43487) (c := 43615) (by decide) (by decide) fastNumerator
      blockNum43359 blockNum43487)) (interval_step (a := 43615) (b := 43871) (c := 44127) (by decide) (by decide) fastNumerator
      (interval_step (a := 43615) (b := 43743) (c := 43871) (by decide) (by decide) fastNumerator
      blockNum43615 blockNum43743) (interval_step (a := 43871) (b := 43999) (c := 44127) (by decide) (by decide) fastNumerator
      blockNum43871 blockNum43999)))) (interval_step (a := 44127) (b := 44895) (c := 45791) (by decide) (by decide) fastNumerator
      (interval_step (a := 44127) (b := 44511) (c := 44895) (by decide) (by decide) fastNumerator
      (interval_step (a := 44127) (b := 44255) (c := 44511) (by decide) (by decide) fastNumerator
      blockNum44127 (interval_step (a := 44255) (b := 44383) (c := 44511) (by decide) (by decide) fastNumerator
      blockNum44255 blockNum44383)) (interval_step (a := 44511) (b := 44639) (c := 44895) (by decide) (by decide) fastNumerator
      blockNum44511 (interval_step (a := 44639) (b := 44767) (c := 44895) (by decide) (by decide) fastNumerator
      blockNum44639 blockNum44767))) (interval_step (a := 44895) (b := 45279) (c := 45791) (by decide) (by decide) fastNumerator
      (interval_step (a := 44895) (b := 45023) (c := 45279) (by decide) (by decide) fastNumerator
      blockNum44895 (interval_step (a := 45023) (b := 45151) (c := 45279) (by decide) (by decide) fastNumerator
      blockNum45023 blockNum45151)) (interval_step (a := 45279) (b := 45535) (c := 45791) (by decide) (by decide) fastNumerator
      (interval_step (a := 45279) (b := 45407) (c := 45535) (by decide) (by decide) fastNumerator
      blockNum45279 blockNum45407) (interval_step (a := 45535) (b := 45663) (c := 45791) (by decide) (by decide) fastNumerator
      blockNum45535 blockNum45663)))))) (interval_step (a := 45791) (b := 48820) (c := 51827) (by decide) (by decide) fastNumerator
      (interval_step (a := 45791) (b := 47156) (c := 48820) (by decide) (by decide) fastNumerator
      (interval_step (a := 45791) (b := 46559) (c := 47156) (by decide) (by decide) fastNumerator
      (interval_step (a := 45791) (b := 46175) (c := 46559) (by decide) (by decide) fastNumerator
      (interval_step (a := 45791) (b := 45919) (c := 46175) (by decide) (by decide) fastNumerator
      blockNum45791 (interval_step (a := 45919) (b := 46047) (c := 46175) (by decide) (by decide) fastNumerator
      blockNum45919 blockNum46047)) (interval_step (a := 46175) (b := 46303) (c := 46559) (by decide) (by decide) fastNumerator
      blockNum46175 (interval_step (a := 46303) (b := 46431) (c := 46559) (by decide) (by decide) fastNumerator
      blockNum46303 blockNum46431))) (interval_step (a := 46559) (b := 46772) (c := 47156) (by decide) (by decide) fastNumerator
      (interval_step (a := 46559) (b := 46643) (c := 46772) (by decide) (by decide) fastNumerator
      blockNum46559 (interval_step (a := 46643) (b := 46644) (c := 46772) (by decide) (by decide) fastNumerator
      blockNum46643 blockNum46644)) (interval_step (a := 46772) (b := 46900) (c := 47156) (by decide) (by decide) fastNumerator
      blockNum46772 (interval_step (a := 46900) (b := 47028) (c := 47156) (by decide) (by decide) fastNumerator
      blockNum46900 blockNum47028)))) (interval_step (a := 47156) (b := 47924) (c := 48820) (by decide) (by decide) fastNumerator
      (interval_step (a := 47156) (b := 47540) (c := 47924) (by decide) (by decide) fastNumerator
      (interval_step (a := 47156) (b := 47284) (c := 47540) (by decide) (by decide) fastNumerator
      blockNum47156 (interval_step (a := 47284) (b := 47412) (c := 47540) (by decide) (by decide) fastNumerator
      blockNum47284 blockNum47412)) (interval_step (a := 47540) (b := 47668) (c := 47924) (by decide) (by decide) fastNumerator
      blockNum47540 (interval_step (a := 47668) (b := 47796) (c := 47924) (by decide) (by decide) fastNumerator
      blockNum47668 blockNum47796))) (interval_step (a := 47924) (b := 48308) (c := 48820) (by decide) (by decide) fastNumerator
      (interval_step (a := 47924) (b := 48052) (c := 48308) (by decide) (by decide) fastNumerator
      blockNum47924 (interval_step (a := 48052) (b := 48180) (c := 48308) (by decide) (by decide) fastNumerator
      blockNum48052 blockNum48180)) (interval_step (a := 48308) (b := 48564) (c := 48820) (by decide) (by decide) fastNumerator
      (interval_step (a := 48308) (b := 48436) (c := 48564) (by decide) (by decide) fastNumerator
      blockNum48308 blockNum48436) (interval_step (a := 48564) (b := 48692) (c := 48820) (by decide) (by decide) fastNumerator
      blockNum48564 blockNum48692))))) (interval_step (a := 48820) (b := 50278) (c := 51827) (by decide) (by decide) fastNumerator
      (interval_step (a := 48820) (b := 49382) (c := 50278) (by decide) (by decide) fastNumerator
      (interval_step (a := 48820) (b := 49204) (c := 49382) (by decide) (by decide) fastNumerator
      (interval_step (a := 48820) (b := 48948) (c := 49204) (by decide) (by decide) fastNumerator
      blockNum48820 (interval_step (a := 48948) (b := 49076) (c := 49204) (by decide) (by decide) fastNumerator
      blockNum48948 blockNum49076)) (interval_step (a := 49204) (b := 49253) (c := 49382) (by decide) (by decide) fastNumerator
      blockNum49204 (interval_step (a := 49253) (b := 49254) (c := 49382) (by decide) (by decide) fastNumerator
      blockNum49253 blockNum49254))) (interval_step (a := 49382) (b := 49766) (c := 50278) (by decide) (by decide) fastNumerator
      (interval_step (a := 49382) (b := 49510) (c := 49766) (by decide) (by decide) fastNumerator
      blockNum49382 (interval_step (a := 49510) (b := 49638) (c := 49766) (by decide) (by decide) fastNumerator
      blockNum49510 blockNum49638)) (interval_step (a := 49766) (b := 50022) (c := 50278) (by decide) (by decide) fastNumerator
      (interval_step (a := 49766) (b := 49894) (c := 50022) (by decide) (by decide) fastNumerator
      blockNum49766 blockNum49894) (interval_step (a := 50022) (b := 50150) (c := 50278) (by decide) (by decide) fastNumerator
      blockNum50022 blockNum50150)))) (interval_step (a := 50278) (b := 51046) (c := 51827) (by decide) (by decide) fastNumerator
      (interval_step (a := 50278) (b := 50662) (c := 51046) (by decide) (by decide) fastNumerator
      (interval_step (a := 50278) (b := 50406) (c := 50662) (by decide) (by decide) fastNumerator
      blockNum50278 (interval_step (a := 50406) (b := 50534) (c := 50662) (by decide) (by decide) fastNumerator
      blockNum50406 blockNum50534)) (interval_step (a := 50662) (b := 50790) (c := 51046) (by decide) (by decide) fastNumerator
      blockNum50662 (interval_step (a := 50790) (b := 50918) (c := 51046) (by decide) (by decide) fastNumerator
      blockNum50790 blockNum50918))) (interval_step (a := 51046) (b := 51430) (c := 51827) (by decide) (by decide) fastNumerator
      (interval_step (a := 51046) (b := 51174) (c := 51430) (by decide) (by decide) fastNumerator
      blockNum51046 (interval_step (a := 51174) (b := 51302) (c := 51430) (by decide) (by decide) fastNumerator
      blockNum51174 blockNum51302)) (interval_step (a := 51430) (b := 51686) (c := 51827) (by decide) (by decide) fastNumerator
      (interval_step (a := 51430) (b := 51558) (c := 51686) (by decide) (by decide) fastNumerator
      blockNum51430 blockNum51558) (interval_step (a := 51686) (b := 51814) (c := 51827) (by decide) (by decide) fastNumerator
      blockNum51686 blockNum51814))))))))), (interval_step (a := 223) (b := 26207) (c := 51827) (by decide) (by decide) fastDenominator
      (interval_step (a := 223) (b := 13151) (c := 26207) (by decide) (by decide) fastDenominator
      (interval_step (a := 223) (b := 6623) (c := 13151) (by decide) (by decide) fastDenominator
      (interval_step (a := 223) (b := 3423) (c := 6623) (by decide) (by decide) fastDenominator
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
      blockDen3167 blockDen3295))))) (interval_step (a := 3423) (b := 4959) (c := 6623) (by decide) (by decide) fastDenominator
      (interval_step (a := 3423) (b := 4191) (c := 4959) (by decide) (by decide) fastDenominator
      (interval_step (a := 3423) (b := 3807) (c := 4191) (by decide) (by decide) fastDenominator
      (interval_step (a := 3423) (b := 3551) (c := 3807) (by decide) (by decide) fastDenominator
      blockDen3423 (interval_step (a := 3551) (b := 3679) (c := 3807) (by decide) (by decide) fastDenominator
      blockDen3551 blockDen3679)) (interval_step (a := 3807) (b := 3935) (c := 4191) (by decide) (by decide) fastDenominator
      blockDen3807 (interval_step (a := 3935) (b := 4063) (c := 4191) (by decide) (by decide) fastDenominator
      blockDen3935 blockDen4063))) (interval_step (a := 4191) (b := 4575) (c := 4959) (by decide) (by decide) fastDenominator
      (interval_step (a := 4191) (b := 4319) (c := 4575) (by decide) (by decide) fastDenominator
      blockDen4191 (interval_step (a := 4319) (b := 4447) (c := 4575) (by decide) (by decide) fastDenominator
      blockDen4319 blockDen4447)) (interval_step (a := 4575) (b := 4703) (c := 4959) (by decide) (by decide) fastDenominator
      blockDen4575 (interval_step (a := 4703) (b := 4831) (c := 4959) (by decide) (by decide) fastDenominator
      blockDen4703 blockDen4831)))) (interval_step (a := 4959) (b := 5727) (c := 6623) (by decide) (by decide) fastDenominator
      (interval_step (a := 4959) (b := 5343) (c := 5727) (by decide) (by decide) fastDenominator
      (interval_step (a := 4959) (b := 5087) (c := 5343) (by decide) (by decide) fastDenominator
      blockDen4959 (interval_step (a := 5087) (b := 5215) (c := 5343) (by decide) (by decide) fastDenominator
      blockDen5087 blockDen5215)) (interval_step (a := 5343) (b := 5471) (c := 5727) (by decide) (by decide) fastDenominator
      blockDen5343 (interval_step (a := 5471) (b := 5599) (c := 5727) (by decide) (by decide) fastDenominator
      blockDen5471 blockDen5599))) (interval_step (a := 5727) (b := 6111) (c := 6623) (by decide) (by decide) fastDenominator
      (interval_step (a := 5727) (b := 5855) (c := 6111) (by decide) (by decide) fastDenominator
      blockDen5727 (interval_step (a := 5855) (b := 5983) (c := 6111) (by decide) (by decide) fastDenominator
      blockDen5855 blockDen5983)) (interval_step (a := 6111) (b := 6367) (c := 6623) (by decide) (by decide) fastDenominator
      (interval_step (a := 6111) (b := 6239) (c := 6367) (by decide) (by decide) fastDenominator
      blockDen6111 blockDen6239) (interval_step (a := 6367) (b := 6495) (c := 6623) (by decide) (by decide) fastDenominator
      blockDen6367 blockDen6495)))))) (interval_step (a := 6623) (b := 9823) (c := 13151) (by decide) (by decide) fastDenominator
      (interval_step (a := 6623) (b := 8159) (c := 9823) (by decide) (by decide) fastDenominator
      (interval_step (a := 6623) (b := 7391) (c := 8159) (by decide) (by decide) fastDenominator
      (interval_step (a := 6623) (b := 7007) (c := 7391) (by decide) (by decide) fastDenominator
      (interval_step (a := 6623) (b := 6751) (c := 7007) (by decide) (by decide) fastDenominator
      blockDen6623 (interval_step (a := 6751) (b := 6879) (c := 7007) (by decide) (by decide) fastDenominator
      blockDen6751 blockDen6879)) (interval_step (a := 7007) (b := 7135) (c := 7391) (by decide) (by decide) fastDenominator
      blockDen7007 (interval_step (a := 7135) (b := 7263) (c := 7391) (by decide) (by decide) fastDenominator
      blockDen7135 blockDen7263))) (interval_step (a := 7391) (b := 7775) (c := 8159) (by decide) (by decide) fastDenominator
      (interval_step (a := 7391) (b := 7519) (c := 7775) (by decide) (by decide) fastDenominator
      blockDen7391 (interval_step (a := 7519) (b := 7647) (c := 7775) (by decide) (by decide) fastDenominator
      blockDen7519 blockDen7647)) (interval_step (a := 7775) (b := 7903) (c := 8159) (by decide) (by decide) fastDenominator
      blockDen7775 (interval_step (a := 7903) (b := 8031) (c := 8159) (by decide) (by decide) fastDenominator
      blockDen7903 blockDen8031)))) (interval_step (a := 8159) (b := 8927) (c := 9823) (by decide) (by decide) fastDenominator
      (interval_step (a := 8159) (b := 8543) (c := 8927) (by decide) (by decide) fastDenominator
      (interval_step (a := 8159) (b := 8287) (c := 8543) (by decide) (by decide) fastDenominator
      blockDen8159 (interval_step (a := 8287) (b := 8415) (c := 8543) (by decide) (by decide) fastDenominator
      blockDen8287 blockDen8415)) (interval_step (a := 8543) (b := 8671) (c := 8927) (by decide) (by decide) fastDenominator
      blockDen8543 (interval_step (a := 8671) (b := 8799) (c := 8927) (by decide) (by decide) fastDenominator
      blockDen8671 blockDen8799))) (interval_step (a := 8927) (b := 9311) (c := 9823) (by decide) (by decide) fastDenominator
      (interval_step (a := 8927) (b := 9055) (c := 9311) (by decide) (by decide) fastDenominator
      blockDen8927 (interval_step (a := 9055) (b := 9183) (c := 9311) (by decide) (by decide) fastDenominator
      blockDen9055 blockDen9183)) (interval_step (a := 9311) (b := 9567) (c := 9823) (by decide) (by decide) fastDenominator
      (interval_step (a := 9311) (b := 9439) (c := 9567) (by decide) (by decide) fastDenominator
      blockDen9311 blockDen9439) (interval_step (a := 9567) (b := 9695) (c := 9823) (by decide) (by decide) fastDenominator
      blockDen9567 blockDen9695))))) (interval_step (a := 9823) (b := 11487) (c := 13151) (by decide) (by decide) fastDenominator
      (interval_step (a := 9823) (b := 10591) (c := 11487) (by decide) (by decide) fastDenominator
      (interval_step (a := 9823) (b := 10207) (c := 10591) (by decide) (by decide) fastDenominator
      (interval_step (a := 9823) (b := 9951) (c := 10207) (by decide) (by decide) fastDenominator
      blockDen9823 (interval_step (a := 9951) (b := 10079) (c := 10207) (by decide) (by decide) fastDenominator
      blockDen9951 blockDen10079)) (interval_step (a := 10207) (b := 10335) (c := 10591) (by decide) (by decide) fastDenominator
      blockDen10207 (interval_step (a := 10335) (b := 10463) (c := 10591) (by decide) (by decide) fastDenominator
      blockDen10335 blockDen10463))) (interval_step (a := 10591) (b := 10975) (c := 11487) (by decide) (by decide) fastDenominator
      (interval_step (a := 10591) (b := 10719) (c := 10975) (by decide) (by decide) fastDenominator
      blockDen10591 (interval_step (a := 10719) (b := 10847) (c := 10975) (by decide) (by decide) fastDenominator
      blockDen10719 blockDen10847)) (interval_step (a := 10975) (b := 11231) (c := 11487) (by decide) (by decide) fastDenominator
      (interval_step (a := 10975) (b := 11103) (c := 11231) (by decide) (by decide) fastDenominator
      blockDen10975 blockDen11103) (interval_step (a := 11231) (b := 11359) (c := 11487) (by decide) (by decide) fastDenominator
      blockDen11231 blockDen11359)))) (interval_step (a := 11487) (b := 12255) (c := 13151) (by decide) (by decide) fastDenominator
      (interval_step (a := 11487) (b := 11871) (c := 12255) (by decide) (by decide) fastDenominator
      (interval_step (a := 11487) (b := 11615) (c := 11871) (by decide) (by decide) fastDenominator
      blockDen11487 (interval_step (a := 11615) (b := 11743) (c := 11871) (by decide) (by decide) fastDenominator
      blockDen11615 blockDen11743)) (interval_step (a := 11871) (b := 11999) (c := 12255) (by decide) (by decide) fastDenominator
      blockDen11871 (interval_step (a := 11999) (b := 12127) (c := 12255) (by decide) (by decide) fastDenominator
      blockDen11999 blockDen12127))) (interval_step (a := 12255) (b := 12639) (c := 13151) (by decide) (by decide) fastDenominator
      (interval_step (a := 12255) (b := 12383) (c := 12639) (by decide) (by decide) fastDenominator
      blockDen12255 (interval_step (a := 12383) (b := 12511) (c := 12639) (by decide) (by decide) fastDenominator
      blockDen12383 blockDen12511)) (interval_step (a := 12639) (b := 12895) (c := 13151) (by decide) (by decide) fastDenominator
      (interval_step (a := 12639) (b := 12767) (c := 12895) (by decide) (by decide) fastDenominator
      blockDen12639 blockDen12767) (interval_step (a := 12895) (b := 13023) (c := 13151) (by decide) (by decide) fastDenominator
      blockDen12895 blockDen13023))))))) (interval_step (a := 13151) (b := 19679) (c := 26207) (by decide) (by decide) fastDenominator
      (interval_step (a := 13151) (b := 16351) (c := 19679) (by decide) (by decide) fastDenominator
      (interval_step (a := 13151) (b := 14687) (c := 16351) (by decide) (by decide) fastDenominator
      (interval_step (a := 13151) (b := 13919) (c := 14687) (by decide) (by decide) fastDenominator
      (interval_step (a := 13151) (b := 13535) (c := 13919) (by decide) (by decide) fastDenominator
      (interval_step (a := 13151) (b := 13279) (c := 13535) (by decide) (by decide) fastDenominator
      blockDen13151 (interval_step (a := 13279) (b := 13407) (c := 13535) (by decide) (by decide) fastDenominator
      blockDen13279 blockDen13407)) (interval_step (a := 13535) (b := 13663) (c := 13919) (by decide) (by decide) fastDenominator
      blockDen13535 (interval_step (a := 13663) (b := 13791) (c := 13919) (by decide) (by decide) fastDenominator
      blockDen13663 blockDen13791))) (interval_step (a := 13919) (b := 14303) (c := 14687) (by decide) (by decide) fastDenominator
      (interval_step (a := 13919) (b := 14047) (c := 14303) (by decide) (by decide) fastDenominator
      blockDen13919 (interval_step (a := 14047) (b := 14175) (c := 14303) (by decide) (by decide) fastDenominator
      blockDen14047 blockDen14175)) (interval_step (a := 14303) (b := 14431) (c := 14687) (by decide) (by decide) fastDenominator
      blockDen14303 (interval_step (a := 14431) (b := 14559) (c := 14687) (by decide) (by decide) fastDenominator
      blockDen14431 blockDen14559)))) (interval_step (a := 14687) (b := 15455) (c := 16351) (by decide) (by decide) fastDenominator
      (interval_step (a := 14687) (b := 15071) (c := 15455) (by decide) (by decide) fastDenominator
      (interval_step (a := 14687) (b := 14815) (c := 15071) (by decide) (by decide) fastDenominator
      blockDen14687 (interval_step (a := 14815) (b := 14943) (c := 15071) (by decide) (by decide) fastDenominator
      blockDen14815 blockDen14943)) (interval_step (a := 15071) (b := 15199) (c := 15455) (by decide) (by decide) fastDenominator
      blockDen15071 (interval_step (a := 15199) (b := 15327) (c := 15455) (by decide) (by decide) fastDenominator
      blockDen15199 blockDen15327))) (interval_step (a := 15455) (b := 15839) (c := 16351) (by decide) (by decide) fastDenominator
      (interval_step (a := 15455) (b := 15583) (c := 15839) (by decide) (by decide) fastDenominator
      blockDen15455 (interval_step (a := 15583) (b := 15711) (c := 15839) (by decide) (by decide) fastDenominator
      blockDen15583 blockDen15711)) (interval_step (a := 15839) (b := 16095) (c := 16351) (by decide) (by decide) fastDenominator
      (interval_step (a := 15839) (b := 15967) (c := 16095) (by decide) (by decide) fastDenominator
      blockDen15839 blockDen15967) (interval_step (a := 16095) (b := 16223) (c := 16351) (by decide) (by decide) fastDenominator
      blockDen16095 blockDen16223))))) (interval_step (a := 16351) (b := 18015) (c := 19679) (by decide) (by decide) fastDenominator
      (interval_step (a := 16351) (b := 17119) (c := 18015) (by decide) (by decide) fastDenominator
      (interval_step (a := 16351) (b := 16735) (c := 17119) (by decide) (by decide) fastDenominator
      (interval_step (a := 16351) (b := 16479) (c := 16735) (by decide) (by decide) fastDenominator
      blockDen16351 (interval_step (a := 16479) (b := 16607) (c := 16735) (by decide) (by decide) fastDenominator
      blockDen16479 blockDen16607)) (interval_step (a := 16735) (b := 16863) (c := 17119) (by decide) (by decide) fastDenominator
      blockDen16735 (interval_step (a := 16863) (b := 16991) (c := 17119) (by decide) (by decide) fastDenominator
      blockDen16863 blockDen16991))) (interval_step (a := 17119) (b := 17503) (c := 18015) (by decide) (by decide) fastDenominator
      (interval_step (a := 17119) (b := 17247) (c := 17503) (by decide) (by decide) fastDenominator
      blockDen17119 (interval_step (a := 17247) (b := 17375) (c := 17503) (by decide) (by decide) fastDenominator
      blockDen17247 blockDen17375)) (interval_step (a := 17503) (b := 17759) (c := 18015) (by decide) (by decide) fastDenominator
      (interval_step (a := 17503) (b := 17631) (c := 17759) (by decide) (by decide) fastDenominator
      blockDen17503 blockDen17631) (interval_step (a := 17759) (b := 17887) (c := 18015) (by decide) (by decide) fastDenominator
      blockDen17759 blockDen17887)))) (interval_step (a := 18015) (b := 18783) (c := 19679) (by decide) (by decide) fastDenominator
      (interval_step (a := 18015) (b := 18399) (c := 18783) (by decide) (by decide) fastDenominator
      (interval_step (a := 18015) (b := 18143) (c := 18399) (by decide) (by decide) fastDenominator
      blockDen18015 (interval_step (a := 18143) (b := 18271) (c := 18399) (by decide) (by decide) fastDenominator
      blockDen18143 blockDen18271)) (interval_step (a := 18399) (b := 18527) (c := 18783) (by decide) (by decide) fastDenominator
      blockDen18399 (interval_step (a := 18527) (b := 18655) (c := 18783) (by decide) (by decide) fastDenominator
      blockDen18527 blockDen18655))) (interval_step (a := 18783) (b := 19167) (c := 19679) (by decide) (by decide) fastDenominator
      (interval_step (a := 18783) (b := 18911) (c := 19167) (by decide) (by decide) fastDenominator
      blockDen18783 (interval_step (a := 18911) (b := 19039) (c := 19167) (by decide) (by decide) fastDenominator
      blockDen18911 blockDen19039)) (interval_step (a := 19167) (b := 19423) (c := 19679) (by decide) (by decide) fastDenominator
      (interval_step (a := 19167) (b := 19295) (c := 19423) (by decide) (by decide) fastDenominator
      blockDen19167 blockDen19295) (interval_step (a := 19423) (b := 19551) (c := 19679) (by decide) (by decide) fastDenominator
      blockDen19423 blockDen19551)))))) (interval_step (a := 19679) (b := 22879) (c := 26207) (by decide) (by decide) fastDenominator
      (interval_step (a := 19679) (b := 21215) (c := 22879) (by decide) (by decide) fastDenominator
      (interval_step (a := 19679) (b := 20447) (c := 21215) (by decide) (by decide) fastDenominator
      (interval_step (a := 19679) (b := 20063) (c := 20447) (by decide) (by decide) fastDenominator
      (interval_step (a := 19679) (b := 19807) (c := 20063) (by decide) (by decide) fastDenominator
      blockDen19679 (interval_step (a := 19807) (b := 19935) (c := 20063) (by decide) (by decide) fastDenominator
      blockDen19807 blockDen19935)) (interval_step (a := 20063) (b := 20191) (c := 20447) (by decide) (by decide) fastDenominator
      blockDen20063 (interval_step (a := 20191) (b := 20319) (c := 20447) (by decide) (by decide) fastDenominator
      blockDen20191 blockDen20319))) (interval_step (a := 20447) (b := 20831) (c := 21215) (by decide) (by decide) fastDenominator
      (interval_step (a := 20447) (b := 20575) (c := 20831) (by decide) (by decide) fastDenominator
      blockDen20447 (interval_step (a := 20575) (b := 20703) (c := 20831) (by decide) (by decide) fastDenominator
      blockDen20575 blockDen20703)) (interval_step (a := 20831) (b := 20959) (c := 21215) (by decide) (by decide) fastDenominator
      blockDen20831 (interval_step (a := 20959) (b := 21087) (c := 21215) (by decide) (by decide) fastDenominator
      blockDen20959 blockDen21087)))) (interval_step (a := 21215) (b := 21983) (c := 22879) (by decide) (by decide) fastDenominator
      (interval_step (a := 21215) (b := 21599) (c := 21983) (by decide) (by decide) fastDenominator
      (interval_step (a := 21215) (b := 21343) (c := 21599) (by decide) (by decide) fastDenominator
      blockDen21215 (interval_step (a := 21343) (b := 21471) (c := 21599) (by decide) (by decide) fastDenominator
      blockDen21343 blockDen21471)) (interval_step (a := 21599) (b := 21727) (c := 21983) (by decide) (by decide) fastDenominator
      blockDen21599 (interval_step (a := 21727) (b := 21855) (c := 21983) (by decide) (by decide) fastDenominator
      blockDen21727 blockDen21855))) (interval_step (a := 21983) (b := 22367) (c := 22879) (by decide) (by decide) fastDenominator
      (interval_step (a := 21983) (b := 22111) (c := 22367) (by decide) (by decide) fastDenominator
      blockDen21983 (interval_step (a := 22111) (b := 22239) (c := 22367) (by decide) (by decide) fastDenominator
      blockDen22111 blockDen22239)) (interval_step (a := 22367) (b := 22623) (c := 22879) (by decide) (by decide) fastDenominator
      (interval_step (a := 22367) (b := 22495) (c := 22623) (by decide) (by decide) fastDenominator
      blockDen22367 blockDen22495) (interval_step (a := 22623) (b := 22751) (c := 22879) (by decide) (by decide) fastDenominator
      blockDen22623 blockDen22751))))) (interval_step (a := 22879) (b := 24543) (c := 26207) (by decide) (by decide) fastDenominator
      (interval_step (a := 22879) (b := 23647) (c := 24543) (by decide) (by decide) fastDenominator
      (interval_step (a := 22879) (b := 23263) (c := 23647) (by decide) (by decide) fastDenominator
      (interval_step (a := 22879) (b := 23007) (c := 23263) (by decide) (by decide) fastDenominator
      blockDen22879 (interval_step (a := 23007) (b := 23135) (c := 23263) (by decide) (by decide) fastDenominator
      blockDen23007 blockDen23135)) (interval_step (a := 23263) (b := 23391) (c := 23647) (by decide) (by decide) fastDenominator
      blockDen23263 (interval_step (a := 23391) (b := 23519) (c := 23647) (by decide) (by decide) fastDenominator
      blockDen23391 blockDen23519))) (interval_step (a := 23647) (b := 24031) (c := 24543) (by decide) (by decide) fastDenominator
      (interval_step (a := 23647) (b := 23775) (c := 24031) (by decide) (by decide) fastDenominator
      blockDen23647 (interval_step (a := 23775) (b := 23903) (c := 24031) (by decide) (by decide) fastDenominator
      blockDen23775 blockDen23903)) (interval_step (a := 24031) (b := 24287) (c := 24543) (by decide) (by decide) fastDenominator
      (interval_step (a := 24031) (b := 24159) (c := 24287) (by decide) (by decide) fastDenominator
      blockDen24031 blockDen24159) (interval_step (a := 24287) (b := 24415) (c := 24543) (by decide) (by decide) fastDenominator
      blockDen24287 blockDen24415)))) (interval_step (a := 24543) (b := 25311) (c := 26207) (by decide) (by decide) fastDenominator
      (interval_step (a := 24543) (b := 24927) (c := 25311) (by decide) (by decide) fastDenominator
      (interval_step (a := 24543) (b := 24671) (c := 24927) (by decide) (by decide) fastDenominator
      blockDen24543 (interval_step (a := 24671) (b := 24799) (c := 24927) (by decide) (by decide) fastDenominator
      blockDen24671 blockDen24799)) (interval_step (a := 24927) (b := 25055) (c := 25311) (by decide) (by decide) fastDenominator
      blockDen24927 (interval_step (a := 25055) (b := 25183) (c := 25311) (by decide) (by decide) fastDenominator
      blockDen25055 blockDen25183))) (interval_step (a := 25311) (b := 25695) (c := 26207) (by decide) (by decide) fastDenominator
      (interval_step (a := 25311) (b := 25439) (c := 25695) (by decide) (by decide) fastDenominator
      blockDen25311 (interval_step (a := 25439) (b := 25567) (c := 25695) (by decide) (by decide) fastDenominator
      blockDen25439 blockDen25567)) (interval_step (a := 25695) (b := 25951) (c := 26207) (by decide) (by decide) fastDenominator
      (interval_step (a := 25695) (b := 25823) (c := 25951) (by decide) (by decide) fastDenominator
      blockDen25695 blockDen25823) (interval_step (a := 25951) (b := 26079) (c := 26207) (by decide) (by decide) fastDenominator
      blockDen25951 blockDen26079)))))))) (interval_step (a := 26207) (b := 39263) (c := 51827) (by decide) (by decide) fastDenominator
      (interval_step (a := 26207) (b := 32735) (c := 39263) (by decide) (by decide) fastDenominator
      (interval_step (a := 26207) (b := 29407) (c := 32735) (by decide) (by decide) fastDenominator
      (interval_step (a := 26207) (b := 27743) (c := 29407) (by decide) (by decide) fastDenominator
      (interval_step (a := 26207) (b := 26975) (c := 27743) (by decide) (by decide) fastDenominator
      (interval_step (a := 26207) (b := 26591) (c := 26975) (by decide) (by decide) fastDenominator
      (interval_step (a := 26207) (b := 26335) (c := 26591) (by decide) (by decide) fastDenominator
      blockDen26207 (interval_step (a := 26335) (b := 26463) (c := 26591) (by decide) (by decide) fastDenominator
      blockDen26335 blockDen26463)) (interval_step (a := 26591) (b := 26719) (c := 26975) (by decide) (by decide) fastDenominator
      blockDen26591 (interval_step (a := 26719) (b := 26847) (c := 26975) (by decide) (by decide) fastDenominator
      blockDen26719 blockDen26847))) (interval_step (a := 26975) (b := 27359) (c := 27743) (by decide) (by decide) fastDenominator
      (interval_step (a := 26975) (b := 27103) (c := 27359) (by decide) (by decide) fastDenominator
      blockDen26975 (interval_step (a := 27103) (b := 27231) (c := 27359) (by decide) (by decide) fastDenominator
      blockDen27103 blockDen27231)) (interval_step (a := 27359) (b := 27487) (c := 27743) (by decide) (by decide) fastDenominator
      blockDen27359 (interval_step (a := 27487) (b := 27615) (c := 27743) (by decide) (by decide) fastDenominator
      blockDen27487 blockDen27615)))) (interval_step (a := 27743) (b := 28511) (c := 29407) (by decide) (by decide) fastDenominator
      (interval_step (a := 27743) (b := 28127) (c := 28511) (by decide) (by decide) fastDenominator
      (interval_step (a := 27743) (b := 27871) (c := 28127) (by decide) (by decide) fastDenominator
      blockDen27743 (interval_step (a := 27871) (b := 27999) (c := 28127) (by decide) (by decide) fastDenominator
      blockDen27871 blockDen27999)) (interval_step (a := 28127) (b := 28255) (c := 28511) (by decide) (by decide) fastDenominator
      blockDen28127 (interval_step (a := 28255) (b := 28383) (c := 28511) (by decide) (by decide) fastDenominator
      blockDen28255 blockDen28383))) (interval_step (a := 28511) (b := 28895) (c := 29407) (by decide) (by decide) fastDenominator
      (interval_step (a := 28511) (b := 28639) (c := 28895) (by decide) (by decide) fastDenominator
      blockDen28511 (interval_step (a := 28639) (b := 28767) (c := 28895) (by decide) (by decide) fastDenominator
      blockDen28639 blockDen28767)) (interval_step (a := 28895) (b := 29151) (c := 29407) (by decide) (by decide) fastDenominator
      (interval_step (a := 28895) (b := 29023) (c := 29151) (by decide) (by decide) fastDenominator
      blockDen28895 blockDen29023) (interval_step (a := 29151) (b := 29279) (c := 29407) (by decide) (by decide) fastDenominator
      blockDen29151 blockDen29279))))) (interval_step (a := 29407) (b := 31071) (c := 32735) (by decide) (by decide) fastDenominator
      (interval_step (a := 29407) (b := 30175) (c := 31071) (by decide) (by decide) fastDenominator
      (interval_step (a := 29407) (b := 29791) (c := 30175) (by decide) (by decide) fastDenominator
      (interval_step (a := 29407) (b := 29535) (c := 29791) (by decide) (by decide) fastDenominator
      blockDen29407 (interval_step (a := 29535) (b := 29663) (c := 29791) (by decide) (by decide) fastDenominator
      blockDen29535 blockDen29663)) (interval_step (a := 29791) (b := 29919) (c := 30175) (by decide) (by decide) fastDenominator
      blockDen29791 (interval_step (a := 29919) (b := 30047) (c := 30175) (by decide) (by decide) fastDenominator
      blockDen29919 blockDen30047))) (interval_step (a := 30175) (b := 30559) (c := 31071) (by decide) (by decide) fastDenominator
      (interval_step (a := 30175) (b := 30303) (c := 30559) (by decide) (by decide) fastDenominator
      blockDen30175 (interval_step (a := 30303) (b := 30431) (c := 30559) (by decide) (by decide) fastDenominator
      blockDen30303 blockDen30431)) (interval_step (a := 30559) (b := 30815) (c := 31071) (by decide) (by decide) fastDenominator
      (interval_step (a := 30559) (b := 30687) (c := 30815) (by decide) (by decide) fastDenominator
      blockDen30559 blockDen30687) (interval_step (a := 30815) (b := 30943) (c := 31071) (by decide) (by decide) fastDenominator
      blockDen30815 blockDen30943)))) (interval_step (a := 31071) (b := 31839) (c := 32735) (by decide) (by decide) fastDenominator
      (interval_step (a := 31071) (b := 31455) (c := 31839) (by decide) (by decide) fastDenominator
      (interval_step (a := 31071) (b := 31199) (c := 31455) (by decide) (by decide) fastDenominator
      blockDen31071 (interval_step (a := 31199) (b := 31327) (c := 31455) (by decide) (by decide) fastDenominator
      blockDen31199 blockDen31327)) (interval_step (a := 31455) (b := 31583) (c := 31839) (by decide) (by decide) fastDenominator
      blockDen31455 (interval_step (a := 31583) (b := 31711) (c := 31839) (by decide) (by decide) fastDenominator
      blockDen31583 blockDen31711))) (interval_step (a := 31839) (b := 32223) (c := 32735) (by decide) (by decide) fastDenominator
      (interval_step (a := 31839) (b := 31967) (c := 32223) (by decide) (by decide) fastDenominator
      blockDen31839 (interval_step (a := 31967) (b := 32095) (c := 32223) (by decide) (by decide) fastDenominator
      blockDen31967 blockDen32095)) (interval_step (a := 32223) (b := 32479) (c := 32735) (by decide) (by decide) fastDenominator
      (interval_step (a := 32223) (b := 32351) (c := 32479) (by decide) (by decide) fastDenominator
      blockDen32223 blockDen32351) (interval_step (a := 32479) (b := 32607) (c := 32735) (by decide) (by decide) fastDenominator
      blockDen32479 blockDen32607)))))) (interval_step (a := 32735) (b := 35935) (c := 39263) (by decide) (by decide) fastDenominator
      (interval_step (a := 32735) (b := 34271) (c := 35935) (by decide) (by decide) fastDenominator
      (interval_step (a := 32735) (b := 33503) (c := 34271) (by decide) (by decide) fastDenominator
      (interval_step (a := 32735) (b := 33119) (c := 33503) (by decide) (by decide) fastDenominator
      (interval_step (a := 32735) (b := 32863) (c := 33119) (by decide) (by decide) fastDenominator
      blockDen32735 (interval_step (a := 32863) (b := 32991) (c := 33119) (by decide) (by decide) fastDenominator
      blockDen32863 blockDen32991)) (interval_step (a := 33119) (b := 33247) (c := 33503) (by decide) (by decide) fastDenominator
      blockDen33119 (interval_step (a := 33247) (b := 33375) (c := 33503) (by decide) (by decide) fastDenominator
      blockDen33247 blockDen33375))) (interval_step (a := 33503) (b := 33887) (c := 34271) (by decide) (by decide) fastDenominator
      (interval_step (a := 33503) (b := 33631) (c := 33887) (by decide) (by decide) fastDenominator
      blockDen33503 (interval_step (a := 33631) (b := 33759) (c := 33887) (by decide) (by decide) fastDenominator
      blockDen33631 blockDen33759)) (interval_step (a := 33887) (b := 34015) (c := 34271) (by decide) (by decide) fastDenominator
      blockDen33887 (interval_step (a := 34015) (b := 34143) (c := 34271) (by decide) (by decide) fastDenominator
      blockDen34015 blockDen34143)))) (interval_step (a := 34271) (b := 35039) (c := 35935) (by decide) (by decide) fastDenominator
      (interval_step (a := 34271) (b := 34655) (c := 35039) (by decide) (by decide) fastDenominator
      (interval_step (a := 34271) (b := 34399) (c := 34655) (by decide) (by decide) fastDenominator
      blockDen34271 (interval_step (a := 34399) (b := 34527) (c := 34655) (by decide) (by decide) fastDenominator
      blockDen34399 blockDen34527)) (interval_step (a := 34655) (b := 34783) (c := 35039) (by decide) (by decide) fastDenominator
      blockDen34655 (interval_step (a := 34783) (b := 34911) (c := 35039) (by decide) (by decide) fastDenominator
      blockDen34783 blockDen34911))) (interval_step (a := 35039) (b := 35423) (c := 35935) (by decide) (by decide) fastDenominator
      (interval_step (a := 35039) (b := 35167) (c := 35423) (by decide) (by decide) fastDenominator
      blockDen35039 (interval_step (a := 35167) (b := 35295) (c := 35423) (by decide) (by decide) fastDenominator
      blockDen35167 blockDen35295)) (interval_step (a := 35423) (b := 35679) (c := 35935) (by decide) (by decide) fastDenominator
      (interval_step (a := 35423) (b := 35551) (c := 35679) (by decide) (by decide) fastDenominator
      blockDen35423 blockDen35551) (interval_step (a := 35679) (b := 35807) (c := 35935) (by decide) (by decide) fastDenominator
      blockDen35679 blockDen35807))))) (interval_step (a := 35935) (b := 37599) (c := 39263) (by decide) (by decide) fastDenominator
      (interval_step (a := 35935) (b := 36703) (c := 37599) (by decide) (by decide) fastDenominator
      (interval_step (a := 35935) (b := 36319) (c := 36703) (by decide) (by decide) fastDenominator
      (interval_step (a := 35935) (b := 36063) (c := 36319) (by decide) (by decide) fastDenominator
      blockDen35935 (interval_step (a := 36063) (b := 36191) (c := 36319) (by decide) (by decide) fastDenominator
      blockDen36063 blockDen36191)) (interval_step (a := 36319) (b := 36447) (c := 36703) (by decide) (by decide) fastDenominator
      blockDen36319 (interval_step (a := 36447) (b := 36575) (c := 36703) (by decide) (by decide) fastDenominator
      blockDen36447 blockDen36575))) (interval_step (a := 36703) (b := 37087) (c := 37599) (by decide) (by decide) fastDenominator
      (interval_step (a := 36703) (b := 36831) (c := 37087) (by decide) (by decide) fastDenominator
      blockDen36703 (interval_step (a := 36831) (b := 36959) (c := 37087) (by decide) (by decide) fastDenominator
      blockDen36831 blockDen36959)) (interval_step (a := 37087) (b := 37343) (c := 37599) (by decide) (by decide) fastDenominator
      (interval_step (a := 37087) (b := 37215) (c := 37343) (by decide) (by decide) fastDenominator
      blockDen37087 blockDen37215) (interval_step (a := 37343) (b := 37471) (c := 37599) (by decide) (by decide) fastDenominator
      blockDen37343 blockDen37471)))) (interval_step (a := 37599) (b := 38367) (c := 39263) (by decide) (by decide) fastDenominator
      (interval_step (a := 37599) (b := 37983) (c := 38367) (by decide) (by decide) fastDenominator
      (interval_step (a := 37599) (b := 37727) (c := 37983) (by decide) (by decide) fastDenominator
      blockDen37599 (interval_step (a := 37727) (b := 37855) (c := 37983) (by decide) (by decide) fastDenominator
      blockDen37727 blockDen37855)) (interval_step (a := 37983) (b := 38111) (c := 38367) (by decide) (by decide) fastDenominator
      blockDen37983 (interval_step (a := 38111) (b := 38239) (c := 38367) (by decide) (by decide) fastDenominator
      blockDen38111 blockDen38239))) (interval_step (a := 38367) (b := 38751) (c := 39263) (by decide) (by decide) fastDenominator
      (interval_step (a := 38367) (b := 38495) (c := 38751) (by decide) (by decide) fastDenominator
      blockDen38367 (interval_step (a := 38495) (b := 38623) (c := 38751) (by decide) (by decide) fastDenominator
      blockDen38495 blockDen38623)) (interval_step (a := 38751) (b := 39007) (c := 39263) (by decide) (by decide) fastDenominator
      (interval_step (a := 38751) (b := 38879) (c := 39007) (by decide) (by decide) fastDenominator
      blockDen38751 blockDen38879) (interval_step (a := 39007) (b := 39135) (c := 39263) (by decide) (by decide) fastDenominator
      blockDen39007 blockDen39135))))))) (interval_step (a := 39263) (b := 45791) (c := 51827) (by decide) (by decide) fastDenominator
      (interval_step (a := 39263) (b := 42463) (c := 45791) (by decide) (by decide) fastDenominator
      (interval_step (a := 39263) (b := 40799) (c := 42463) (by decide) (by decide) fastDenominator
      (interval_step (a := 39263) (b := 40031) (c := 40799) (by decide) (by decide) fastDenominator
      (interval_step (a := 39263) (b := 39647) (c := 40031) (by decide) (by decide) fastDenominator
      (interval_step (a := 39263) (b := 39391) (c := 39647) (by decide) (by decide) fastDenominator
      blockDen39263 (interval_step (a := 39391) (b := 39519) (c := 39647) (by decide) (by decide) fastDenominator
      blockDen39391 blockDen39519)) (interval_step (a := 39647) (b := 39775) (c := 40031) (by decide) (by decide) fastDenominator
      blockDen39647 (interval_step (a := 39775) (b := 39903) (c := 40031) (by decide) (by decide) fastDenominator
      blockDen39775 blockDen39903))) (interval_step (a := 40031) (b := 40415) (c := 40799) (by decide) (by decide) fastDenominator
      (interval_step (a := 40031) (b := 40159) (c := 40415) (by decide) (by decide) fastDenominator
      blockDen40031 (interval_step (a := 40159) (b := 40287) (c := 40415) (by decide) (by decide) fastDenominator
      blockDen40159 blockDen40287)) (interval_step (a := 40415) (b := 40543) (c := 40799) (by decide) (by decide) fastDenominator
      blockDen40415 (interval_step (a := 40543) (b := 40671) (c := 40799) (by decide) (by decide) fastDenominator
      blockDen40543 blockDen40671)))) (interval_step (a := 40799) (b := 41567) (c := 42463) (by decide) (by decide) fastDenominator
      (interval_step (a := 40799) (b := 41183) (c := 41567) (by decide) (by decide) fastDenominator
      (interval_step (a := 40799) (b := 40927) (c := 41183) (by decide) (by decide) fastDenominator
      blockDen40799 (interval_step (a := 40927) (b := 41055) (c := 41183) (by decide) (by decide) fastDenominator
      blockDen40927 blockDen41055)) (interval_step (a := 41183) (b := 41311) (c := 41567) (by decide) (by decide) fastDenominator
      blockDen41183 (interval_step (a := 41311) (b := 41439) (c := 41567) (by decide) (by decide) fastDenominator
      blockDen41311 blockDen41439))) (interval_step (a := 41567) (b := 41951) (c := 42463) (by decide) (by decide) fastDenominator
      (interval_step (a := 41567) (b := 41695) (c := 41951) (by decide) (by decide) fastDenominator
      blockDen41567 (interval_step (a := 41695) (b := 41823) (c := 41951) (by decide) (by decide) fastDenominator
      blockDen41695 blockDen41823)) (interval_step (a := 41951) (b := 42207) (c := 42463) (by decide) (by decide) fastDenominator
      (interval_step (a := 41951) (b := 42079) (c := 42207) (by decide) (by decide) fastDenominator
      blockDen41951 blockDen42079) (interval_step (a := 42207) (b := 42335) (c := 42463) (by decide) (by decide) fastDenominator
      blockDen42207 blockDen42335))))) (interval_step (a := 42463) (b := 44127) (c := 45791) (by decide) (by decide) fastDenominator
      (interval_step (a := 42463) (b := 43231) (c := 44127) (by decide) (by decide) fastDenominator
      (interval_step (a := 42463) (b := 42847) (c := 43231) (by decide) (by decide) fastDenominator
      (interval_step (a := 42463) (b := 42591) (c := 42847) (by decide) (by decide) fastDenominator
      blockDen42463 (interval_step (a := 42591) (b := 42719) (c := 42847) (by decide) (by decide) fastDenominator
      blockDen42591 blockDen42719)) (interval_step (a := 42847) (b := 42975) (c := 43231) (by decide) (by decide) fastDenominator
      blockDen42847 (interval_step (a := 42975) (b := 43103) (c := 43231) (by decide) (by decide) fastDenominator
      blockDen42975 blockDen43103))) (interval_step (a := 43231) (b := 43615) (c := 44127) (by decide) (by decide) fastDenominator
      (interval_step (a := 43231) (b := 43359) (c := 43615) (by decide) (by decide) fastDenominator
      blockDen43231 (interval_step (a := 43359) (b := 43487) (c := 43615) (by decide) (by decide) fastDenominator
      blockDen43359 blockDen43487)) (interval_step (a := 43615) (b := 43871) (c := 44127) (by decide) (by decide) fastDenominator
      (interval_step (a := 43615) (b := 43743) (c := 43871) (by decide) (by decide) fastDenominator
      blockDen43615 blockDen43743) (interval_step (a := 43871) (b := 43999) (c := 44127) (by decide) (by decide) fastDenominator
      blockDen43871 blockDen43999)))) (interval_step (a := 44127) (b := 44895) (c := 45791) (by decide) (by decide) fastDenominator
      (interval_step (a := 44127) (b := 44511) (c := 44895) (by decide) (by decide) fastDenominator
      (interval_step (a := 44127) (b := 44255) (c := 44511) (by decide) (by decide) fastDenominator
      blockDen44127 (interval_step (a := 44255) (b := 44383) (c := 44511) (by decide) (by decide) fastDenominator
      blockDen44255 blockDen44383)) (interval_step (a := 44511) (b := 44639) (c := 44895) (by decide) (by decide) fastDenominator
      blockDen44511 (interval_step (a := 44639) (b := 44767) (c := 44895) (by decide) (by decide) fastDenominator
      blockDen44639 blockDen44767))) (interval_step (a := 44895) (b := 45279) (c := 45791) (by decide) (by decide) fastDenominator
      (interval_step (a := 44895) (b := 45023) (c := 45279) (by decide) (by decide) fastDenominator
      blockDen44895 (interval_step (a := 45023) (b := 45151) (c := 45279) (by decide) (by decide) fastDenominator
      blockDen45023 blockDen45151)) (interval_step (a := 45279) (b := 45535) (c := 45791) (by decide) (by decide) fastDenominator
      (interval_step (a := 45279) (b := 45407) (c := 45535) (by decide) (by decide) fastDenominator
      blockDen45279 blockDen45407) (interval_step (a := 45535) (b := 45663) (c := 45791) (by decide) (by decide) fastDenominator
      blockDen45535 blockDen45663)))))) (interval_step (a := 45791) (b := 48820) (c := 51827) (by decide) (by decide) fastDenominator
      (interval_step (a := 45791) (b := 47156) (c := 48820) (by decide) (by decide) fastDenominator
      (interval_step (a := 45791) (b := 46559) (c := 47156) (by decide) (by decide) fastDenominator
      (interval_step (a := 45791) (b := 46175) (c := 46559) (by decide) (by decide) fastDenominator
      (interval_step (a := 45791) (b := 45919) (c := 46175) (by decide) (by decide) fastDenominator
      blockDen45791 (interval_step (a := 45919) (b := 46047) (c := 46175) (by decide) (by decide) fastDenominator
      blockDen45919 blockDen46047)) (interval_step (a := 46175) (b := 46303) (c := 46559) (by decide) (by decide) fastDenominator
      blockDen46175 (interval_step (a := 46303) (b := 46431) (c := 46559) (by decide) (by decide) fastDenominator
      blockDen46303 blockDen46431))) (interval_step (a := 46559) (b := 46772) (c := 47156) (by decide) (by decide) fastDenominator
      (interval_step (a := 46559) (b := 46643) (c := 46772) (by decide) (by decide) fastDenominator
      blockDen46559 (interval_step (a := 46643) (b := 46644) (c := 46772) (by decide) (by decide) fastDenominator
      blockDen46643 blockDen46644)) (interval_step (a := 46772) (b := 46900) (c := 47156) (by decide) (by decide) fastDenominator
      blockDen46772 (interval_step (a := 46900) (b := 47028) (c := 47156) (by decide) (by decide) fastDenominator
      blockDen46900 blockDen47028)))) (interval_step (a := 47156) (b := 47924) (c := 48820) (by decide) (by decide) fastDenominator
      (interval_step (a := 47156) (b := 47540) (c := 47924) (by decide) (by decide) fastDenominator
      (interval_step (a := 47156) (b := 47284) (c := 47540) (by decide) (by decide) fastDenominator
      blockDen47156 (interval_step (a := 47284) (b := 47412) (c := 47540) (by decide) (by decide) fastDenominator
      blockDen47284 blockDen47412)) (interval_step (a := 47540) (b := 47668) (c := 47924) (by decide) (by decide) fastDenominator
      blockDen47540 (interval_step (a := 47668) (b := 47796) (c := 47924) (by decide) (by decide) fastDenominator
      blockDen47668 blockDen47796))) (interval_step (a := 47924) (b := 48308) (c := 48820) (by decide) (by decide) fastDenominator
      (interval_step (a := 47924) (b := 48052) (c := 48308) (by decide) (by decide) fastDenominator
      blockDen47924 (interval_step (a := 48052) (b := 48180) (c := 48308) (by decide) (by decide) fastDenominator
      blockDen48052 blockDen48180)) (interval_step (a := 48308) (b := 48564) (c := 48820) (by decide) (by decide) fastDenominator
      (interval_step (a := 48308) (b := 48436) (c := 48564) (by decide) (by decide) fastDenominator
      blockDen48308 blockDen48436) (interval_step (a := 48564) (b := 48692) (c := 48820) (by decide) (by decide) fastDenominator
      blockDen48564 blockDen48692))))) (interval_step (a := 48820) (b := 50278) (c := 51827) (by decide) (by decide) fastDenominator
      (interval_step (a := 48820) (b := 49382) (c := 50278) (by decide) (by decide) fastDenominator
      (interval_step (a := 48820) (b := 49204) (c := 49382) (by decide) (by decide) fastDenominator
      (interval_step (a := 48820) (b := 48948) (c := 49204) (by decide) (by decide) fastDenominator
      blockDen48820 (interval_step (a := 48948) (b := 49076) (c := 49204) (by decide) (by decide) fastDenominator
      blockDen48948 blockDen49076)) (interval_step (a := 49204) (b := 49253) (c := 49382) (by decide) (by decide) fastDenominator
      blockDen49204 (interval_step (a := 49253) (b := 49254) (c := 49382) (by decide) (by decide) fastDenominator
      blockDen49253 blockDen49254))) (interval_step (a := 49382) (b := 49766) (c := 50278) (by decide) (by decide) fastDenominator
      (interval_step (a := 49382) (b := 49510) (c := 49766) (by decide) (by decide) fastDenominator
      blockDen49382 (interval_step (a := 49510) (b := 49638) (c := 49766) (by decide) (by decide) fastDenominator
      blockDen49510 blockDen49638)) (interval_step (a := 49766) (b := 50022) (c := 50278) (by decide) (by decide) fastDenominator
      (interval_step (a := 49766) (b := 49894) (c := 50022) (by decide) (by decide) fastDenominator
      blockDen49766 blockDen49894) (interval_step (a := 50022) (b := 50150) (c := 50278) (by decide) (by decide) fastDenominator
      blockDen50022 blockDen50150)))) (interval_step (a := 50278) (b := 51046) (c := 51827) (by decide) (by decide) fastDenominator
      (interval_step (a := 50278) (b := 50662) (c := 51046) (by decide) (by decide) fastDenominator
      (interval_step (a := 50278) (b := 50406) (c := 50662) (by decide) (by decide) fastDenominator
      blockDen50278 (interval_step (a := 50406) (b := 50534) (c := 50662) (by decide) (by decide) fastDenominator
      blockDen50406 blockDen50534)) (interval_step (a := 50662) (b := 50790) (c := 51046) (by decide) (by decide) fastDenominator
      blockDen50662 (interval_step (a := 50790) (b := 50918) (c := 51046) (by decide) (by decide) fastDenominator
      blockDen50790 blockDen50918))) (interval_step (a := 51046) (b := 51430) (c := 51827) (by decide) (by decide) fastDenominator
      (interval_step (a := 51046) (b := 51174) (c := 51430) (by decide) (by decide) fastDenominator
      blockDen51046 (interval_step (a := 51174) (b := 51302) (c := 51430) (by decide) (by decide) fastDenominator
      blockDen51174 blockDen51302)) (interval_step (a := 51430) (b := 51686) (c := 51827) (by decide) (by decide) fastDenominator
      (interval_step (a := 51430) (b := 51558) (c := 51686) (by decide) (by decide) fastDenominator
      blockDen51430 blockDen51558) (interval_step (a := 51686) (b := 51814) (c := 51827) (by decide) (by decide) fastDenominator
      blockDen51686 blockDen51814)))))))))]
  decide +kernel

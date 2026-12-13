import NortonProduct47_5015

open scoped BigOperators

theorem product_check_47_5016 : 2 < productFrom 47 5016 := by
  rw [prime_segment (a := 211) (b := 49254) (by decide) prime_count_211 prime_count_49254,
    scaled_product]
  have hd : (0 : ℚ) < ↑(∏ p ∈ Finset.Ico 211 49254, denominatorAt p) := by
    exact_mod_cast denominator_pos 211 49254
  apply (lt_div_iff₀ hd).mpr
  suffices hx : 2 * (∏ p ∈ Finset.Ico 211 49254, denominatorAt p) < (∏ p ∈ Finset.Ico 211 49254, numeratorAt p) by exact_mod_cast hx
  rw [numerator_fast 211 49254 (by decide), denominator_fast 211 49254 (by decide),
    (interval_step (a := 211) (b := 24799) (c := 49254) (by decide) (by decide) fastNumerator
      (interval_step (a := 211) (b := 12383) (c := 24799) (by decide) (by decide) fastNumerator
      (interval_step (a := 211) (b := 6239) (c := 12383) (by decide) (by decide) fastNumerator
      (interval_step (a := 211) (b := 3167) (c := 6239) (by decide) (by decide) fastNumerator
      (interval_step (a := 211) (b := 1631) (c := 3167) (by decide) (by decide) fastNumerator
      (interval_step (a := 211) (b := 863) (c := 1631) (by decide) (by decide) fastNumerator
      (interval_step (a := 211) (b := 479) (c := 863) (by decide) (by decide) fastNumerator
      (interval_step (a := 211) (b := 223) (c := 479) (by decide) (by decide) fastNumerator
      blockNum211 (interval_step (a := 223) (b := 351) (c := 479) (by decide) (by decide) fastNumerator
      blockNum223 blockNum351)) (interval_step (a := 479) (b := 607) (c := 863) (by decide) (by decide) fastNumerator
      blockNum479 (interval_step (a := 607) (b := 735) (c := 863) (by decide) (by decide) fastNumerator
      blockNum607 blockNum735))) (interval_step (a := 863) (b := 1247) (c := 1631) (by decide) (by decide) fastNumerator
      (interval_step (a := 863) (b := 991) (c := 1247) (by decide) (by decide) fastNumerator
      blockNum863 (interval_step (a := 991) (b := 1119) (c := 1247) (by decide) (by decide) fastNumerator
      blockNum991 blockNum1119)) (interval_step (a := 1247) (b := 1375) (c := 1631) (by decide) (by decide) fastNumerator
      blockNum1247 (interval_step (a := 1375) (b := 1503) (c := 1631) (by decide) (by decide) fastNumerator
      blockNum1375 blockNum1503)))) (interval_step (a := 1631) (b := 2399) (c := 3167) (by decide) (by decide) fastNumerator
      (interval_step (a := 1631) (b := 2015) (c := 2399) (by decide) (by decide) fastNumerator
      (interval_step (a := 1631) (b := 1759) (c := 2015) (by decide) (by decide) fastNumerator
      blockNum1631 (interval_step (a := 1759) (b := 1887) (c := 2015) (by decide) (by decide) fastNumerator
      blockNum1759 blockNum1887)) (interval_step (a := 2015) (b := 2143) (c := 2399) (by decide) (by decide) fastNumerator
      blockNum2015 (interval_step (a := 2143) (b := 2271) (c := 2399) (by decide) (by decide) fastNumerator
      blockNum2143 blockNum2271))) (interval_step (a := 2399) (b := 2783) (c := 3167) (by decide) (by decide) fastNumerator
      (interval_step (a := 2399) (b := 2527) (c := 2783) (by decide) (by decide) fastNumerator
      blockNum2399 (interval_step (a := 2527) (b := 2655) (c := 2783) (by decide) (by decide) fastNumerator
      blockNum2527 blockNum2655)) (interval_step (a := 2783) (b := 2911) (c := 3167) (by decide) (by decide) fastNumerator
      blockNum2783 (interval_step (a := 2911) (b := 3039) (c := 3167) (by decide) (by decide) fastNumerator
      blockNum2911 blockNum3039))))) (interval_step (a := 3167) (b := 4703) (c := 6239) (by decide) (by decide) fastNumerator
      (interval_step (a := 3167) (b := 3935) (c := 4703) (by decide) (by decide) fastNumerator
      (interval_step (a := 3167) (b := 3551) (c := 3935) (by decide) (by decide) fastNumerator
      (interval_step (a := 3167) (b := 3295) (c := 3551) (by decide) (by decide) fastNumerator
      blockNum3167 (interval_step (a := 3295) (b := 3423) (c := 3551) (by decide) (by decide) fastNumerator
      blockNum3295 blockNum3423)) (interval_step (a := 3551) (b := 3679) (c := 3935) (by decide) (by decide) fastNumerator
      blockNum3551 (interval_step (a := 3679) (b := 3807) (c := 3935) (by decide) (by decide) fastNumerator
      blockNum3679 blockNum3807))) (interval_step (a := 3935) (b := 4319) (c := 4703) (by decide) (by decide) fastNumerator
      (interval_step (a := 3935) (b := 4063) (c := 4319) (by decide) (by decide) fastNumerator
      blockNum3935 (interval_step (a := 4063) (b := 4191) (c := 4319) (by decide) (by decide) fastNumerator
      blockNum4063 blockNum4191)) (interval_step (a := 4319) (b := 4447) (c := 4703) (by decide) (by decide) fastNumerator
      blockNum4319 (interval_step (a := 4447) (b := 4575) (c := 4703) (by decide) (by decide) fastNumerator
      blockNum4447 blockNum4575)))) (interval_step (a := 4703) (b := 5471) (c := 6239) (by decide) (by decide) fastNumerator
      (interval_step (a := 4703) (b := 5087) (c := 5471) (by decide) (by decide) fastNumerator
      (interval_step (a := 4703) (b := 4831) (c := 5087) (by decide) (by decide) fastNumerator
      blockNum4703 (interval_step (a := 4831) (b := 4959) (c := 5087) (by decide) (by decide) fastNumerator
      blockNum4831 blockNum4959)) (interval_step (a := 5087) (b := 5215) (c := 5471) (by decide) (by decide) fastNumerator
      blockNum5087 (interval_step (a := 5215) (b := 5343) (c := 5471) (by decide) (by decide) fastNumerator
      blockNum5215 blockNum5343))) (interval_step (a := 5471) (b := 5855) (c := 6239) (by decide) (by decide) fastNumerator
      (interval_step (a := 5471) (b := 5599) (c := 5855) (by decide) (by decide) fastNumerator
      blockNum5471 (interval_step (a := 5599) (b := 5727) (c := 5855) (by decide) (by decide) fastNumerator
      blockNum5599 blockNum5727)) (interval_step (a := 5855) (b := 5983) (c := 6239) (by decide) (by decide) fastNumerator
      blockNum5855 (interval_step (a := 5983) (b := 6111) (c := 6239) (by decide) (by decide) fastNumerator
      blockNum5983 blockNum6111)))))) (interval_step (a := 6239) (b := 9311) (c := 12383) (by decide) (by decide) fastNumerator
      (interval_step (a := 6239) (b := 7775) (c := 9311) (by decide) (by decide) fastNumerator
      (interval_step (a := 6239) (b := 7007) (c := 7775) (by decide) (by decide) fastNumerator
      (interval_step (a := 6239) (b := 6623) (c := 7007) (by decide) (by decide) fastNumerator
      (interval_step (a := 6239) (b := 6367) (c := 6623) (by decide) (by decide) fastNumerator
      blockNum6239 (interval_step (a := 6367) (b := 6495) (c := 6623) (by decide) (by decide) fastNumerator
      blockNum6367 blockNum6495)) (interval_step (a := 6623) (b := 6751) (c := 7007) (by decide) (by decide) fastNumerator
      blockNum6623 (interval_step (a := 6751) (b := 6879) (c := 7007) (by decide) (by decide) fastNumerator
      blockNum6751 blockNum6879))) (interval_step (a := 7007) (b := 7391) (c := 7775) (by decide) (by decide) fastNumerator
      (interval_step (a := 7007) (b := 7135) (c := 7391) (by decide) (by decide) fastNumerator
      blockNum7007 (interval_step (a := 7135) (b := 7263) (c := 7391) (by decide) (by decide) fastNumerator
      blockNum7135 blockNum7263)) (interval_step (a := 7391) (b := 7519) (c := 7775) (by decide) (by decide) fastNumerator
      blockNum7391 (interval_step (a := 7519) (b := 7647) (c := 7775) (by decide) (by decide) fastNumerator
      blockNum7519 blockNum7647)))) (interval_step (a := 7775) (b := 8543) (c := 9311) (by decide) (by decide) fastNumerator
      (interval_step (a := 7775) (b := 8159) (c := 8543) (by decide) (by decide) fastNumerator
      (interval_step (a := 7775) (b := 7903) (c := 8159) (by decide) (by decide) fastNumerator
      blockNum7775 (interval_step (a := 7903) (b := 8031) (c := 8159) (by decide) (by decide) fastNumerator
      blockNum7903 blockNum8031)) (interval_step (a := 8159) (b := 8287) (c := 8543) (by decide) (by decide) fastNumerator
      blockNum8159 (interval_step (a := 8287) (b := 8415) (c := 8543) (by decide) (by decide) fastNumerator
      blockNum8287 blockNum8415))) (interval_step (a := 8543) (b := 8927) (c := 9311) (by decide) (by decide) fastNumerator
      (interval_step (a := 8543) (b := 8671) (c := 8927) (by decide) (by decide) fastNumerator
      blockNum8543 (interval_step (a := 8671) (b := 8799) (c := 8927) (by decide) (by decide) fastNumerator
      blockNum8671 blockNum8799)) (interval_step (a := 8927) (b := 9055) (c := 9311) (by decide) (by decide) fastNumerator
      blockNum8927 (interval_step (a := 9055) (b := 9183) (c := 9311) (by decide) (by decide) fastNumerator
      blockNum9055 blockNum9183))))) (interval_step (a := 9311) (b := 10847) (c := 12383) (by decide) (by decide) fastNumerator
      (interval_step (a := 9311) (b := 10079) (c := 10847) (by decide) (by decide) fastNumerator
      (interval_step (a := 9311) (b := 9695) (c := 10079) (by decide) (by decide) fastNumerator
      (interval_step (a := 9311) (b := 9439) (c := 9695) (by decide) (by decide) fastNumerator
      blockNum9311 (interval_step (a := 9439) (b := 9567) (c := 9695) (by decide) (by decide) fastNumerator
      blockNum9439 blockNum9567)) (interval_step (a := 9695) (b := 9823) (c := 10079) (by decide) (by decide) fastNumerator
      blockNum9695 (interval_step (a := 9823) (b := 9951) (c := 10079) (by decide) (by decide) fastNumerator
      blockNum9823 blockNum9951))) (interval_step (a := 10079) (b := 10463) (c := 10847) (by decide) (by decide) fastNumerator
      (interval_step (a := 10079) (b := 10207) (c := 10463) (by decide) (by decide) fastNumerator
      blockNum10079 (interval_step (a := 10207) (b := 10335) (c := 10463) (by decide) (by decide) fastNumerator
      blockNum10207 blockNum10335)) (interval_step (a := 10463) (b := 10591) (c := 10847) (by decide) (by decide) fastNumerator
      blockNum10463 (interval_step (a := 10591) (b := 10719) (c := 10847) (by decide) (by decide) fastNumerator
      blockNum10591 blockNum10719)))) (interval_step (a := 10847) (b := 11615) (c := 12383) (by decide) (by decide) fastNumerator
      (interval_step (a := 10847) (b := 11231) (c := 11615) (by decide) (by decide) fastNumerator
      (interval_step (a := 10847) (b := 10975) (c := 11231) (by decide) (by decide) fastNumerator
      blockNum10847 (interval_step (a := 10975) (b := 11103) (c := 11231) (by decide) (by decide) fastNumerator
      blockNum10975 blockNum11103)) (interval_step (a := 11231) (b := 11359) (c := 11615) (by decide) (by decide) fastNumerator
      blockNum11231 (interval_step (a := 11359) (b := 11487) (c := 11615) (by decide) (by decide) fastNumerator
      blockNum11359 blockNum11487))) (interval_step (a := 11615) (b := 11999) (c := 12383) (by decide) (by decide) fastNumerator
      (interval_step (a := 11615) (b := 11743) (c := 11999) (by decide) (by decide) fastNumerator
      blockNum11615 (interval_step (a := 11743) (b := 11871) (c := 11999) (by decide) (by decide) fastNumerator
      blockNum11743 blockNum11871)) (interval_step (a := 11999) (b := 12127) (c := 12383) (by decide) (by decide) fastNumerator
      blockNum11999 (interval_step (a := 12127) (b := 12255) (c := 12383) (by decide) (by decide) fastNumerator
      blockNum12127 blockNum12255))))))) (interval_step (a := 12383) (b := 18527) (c := 24799) (by decide) (by decide) fastNumerator
      (interval_step (a := 12383) (b := 15455) (c := 18527) (by decide) (by decide) fastNumerator
      (interval_step (a := 12383) (b := 13919) (c := 15455) (by decide) (by decide) fastNumerator
      (interval_step (a := 12383) (b := 13151) (c := 13919) (by decide) (by decide) fastNumerator
      (interval_step (a := 12383) (b := 12767) (c := 13151) (by decide) (by decide) fastNumerator
      (interval_step (a := 12383) (b := 12511) (c := 12767) (by decide) (by decide) fastNumerator
      blockNum12383 (interval_step (a := 12511) (b := 12639) (c := 12767) (by decide) (by decide) fastNumerator
      blockNum12511 blockNum12639)) (interval_step (a := 12767) (b := 12895) (c := 13151) (by decide) (by decide) fastNumerator
      blockNum12767 (interval_step (a := 12895) (b := 13023) (c := 13151) (by decide) (by decide) fastNumerator
      blockNum12895 blockNum13023))) (interval_step (a := 13151) (b := 13535) (c := 13919) (by decide) (by decide) fastNumerator
      (interval_step (a := 13151) (b := 13279) (c := 13535) (by decide) (by decide) fastNumerator
      blockNum13151 (interval_step (a := 13279) (b := 13407) (c := 13535) (by decide) (by decide) fastNumerator
      blockNum13279 blockNum13407)) (interval_step (a := 13535) (b := 13663) (c := 13919) (by decide) (by decide) fastNumerator
      blockNum13535 (interval_step (a := 13663) (b := 13791) (c := 13919) (by decide) (by decide) fastNumerator
      blockNum13663 blockNum13791)))) (interval_step (a := 13919) (b := 14687) (c := 15455) (by decide) (by decide) fastNumerator
      (interval_step (a := 13919) (b := 14303) (c := 14687) (by decide) (by decide) fastNumerator
      (interval_step (a := 13919) (b := 14047) (c := 14303) (by decide) (by decide) fastNumerator
      blockNum13919 (interval_step (a := 14047) (b := 14175) (c := 14303) (by decide) (by decide) fastNumerator
      blockNum14047 blockNum14175)) (interval_step (a := 14303) (b := 14431) (c := 14687) (by decide) (by decide) fastNumerator
      blockNum14303 (interval_step (a := 14431) (b := 14559) (c := 14687) (by decide) (by decide) fastNumerator
      blockNum14431 blockNum14559))) (interval_step (a := 14687) (b := 15071) (c := 15455) (by decide) (by decide) fastNumerator
      (interval_step (a := 14687) (b := 14815) (c := 15071) (by decide) (by decide) fastNumerator
      blockNum14687 (interval_step (a := 14815) (b := 14943) (c := 15071) (by decide) (by decide) fastNumerator
      blockNum14815 blockNum14943)) (interval_step (a := 15071) (b := 15199) (c := 15455) (by decide) (by decide) fastNumerator
      blockNum15071 (interval_step (a := 15199) (b := 15327) (c := 15455) (by decide) (by decide) fastNumerator
      blockNum15199 blockNum15327))))) (interval_step (a := 15455) (b := 16991) (c := 18527) (by decide) (by decide) fastNumerator
      (interval_step (a := 15455) (b := 16223) (c := 16991) (by decide) (by decide) fastNumerator
      (interval_step (a := 15455) (b := 15839) (c := 16223) (by decide) (by decide) fastNumerator
      (interval_step (a := 15455) (b := 15583) (c := 15839) (by decide) (by decide) fastNumerator
      blockNum15455 (interval_step (a := 15583) (b := 15711) (c := 15839) (by decide) (by decide) fastNumerator
      blockNum15583 blockNum15711)) (interval_step (a := 15839) (b := 15967) (c := 16223) (by decide) (by decide) fastNumerator
      blockNum15839 (interval_step (a := 15967) (b := 16095) (c := 16223) (by decide) (by decide) fastNumerator
      blockNum15967 blockNum16095))) (interval_step (a := 16223) (b := 16607) (c := 16991) (by decide) (by decide) fastNumerator
      (interval_step (a := 16223) (b := 16351) (c := 16607) (by decide) (by decide) fastNumerator
      blockNum16223 (interval_step (a := 16351) (b := 16479) (c := 16607) (by decide) (by decide) fastNumerator
      blockNum16351 blockNum16479)) (interval_step (a := 16607) (b := 16735) (c := 16991) (by decide) (by decide) fastNumerator
      blockNum16607 (interval_step (a := 16735) (b := 16863) (c := 16991) (by decide) (by decide) fastNumerator
      blockNum16735 blockNum16863)))) (interval_step (a := 16991) (b := 17759) (c := 18527) (by decide) (by decide) fastNumerator
      (interval_step (a := 16991) (b := 17375) (c := 17759) (by decide) (by decide) fastNumerator
      (interval_step (a := 16991) (b := 17119) (c := 17375) (by decide) (by decide) fastNumerator
      blockNum16991 (interval_step (a := 17119) (b := 17247) (c := 17375) (by decide) (by decide) fastNumerator
      blockNum17119 blockNum17247)) (interval_step (a := 17375) (b := 17503) (c := 17759) (by decide) (by decide) fastNumerator
      blockNum17375 (interval_step (a := 17503) (b := 17631) (c := 17759) (by decide) (by decide) fastNumerator
      blockNum17503 blockNum17631))) (interval_step (a := 17759) (b := 18143) (c := 18527) (by decide) (by decide) fastNumerator
      (interval_step (a := 17759) (b := 17887) (c := 18143) (by decide) (by decide) fastNumerator
      blockNum17759 (interval_step (a := 17887) (b := 18015) (c := 18143) (by decide) (by decide) fastNumerator
      blockNum17887 blockNum18015)) (interval_step (a := 18143) (b := 18271) (c := 18527) (by decide) (by decide) fastNumerator
      blockNum18143 (interval_step (a := 18271) (b := 18399) (c := 18527) (by decide) (by decide) fastNumerator
      blockNum18271 blockNum18399)))))) (interval_step (a := 18527) (b := 21599) (c := 24799) (by decide) (by decide) fastNumerator
      (interval_step (a := 18527) (b := 20063) (c := 21599) (by decide) (by decide) fastNumerator
      (interval_step (a := 18527) (b := 19295) (c := 20063) (by decide) (by decide) fastNumerator
      (interval_step (a := 18527) (b := 18911) (c := 19295) (by decide) (by decide) fastNumerator
      (interval_step (a := 18527) (b := 18655) (c := 18911) (by decide) (by decide) fastNumerator
      blockNum18527 (interval_step (a := 18655) (b := 18783) (c := 18911) (by decide) (by decide) fastNumerator
      blockNum18655 blockNum18783)) (interval_step (a := 18911) (b := 19039) (c := 19295) (by decide) (by decide) fastNumerator
      blockNum18911 (interval_step (a := 19039) (b := 19167) (c := 19295) (by decide) (by decide) fastNumerator
      blockNum19039 blockNum19167))) (interval_step (a := 19295) (b := 19679) (c := 20063) (by decide) (by decide) fastNumerator
      (interval_step (a := 19295) (b := 19423) (c := 19679) (by decide) (by decide) fastNumerator
      blockNum19295 (interval_step (a := 19423) (b := 19551) (c := 19679) (by decide) (by decide) fastNumerator
      blockNum19423 blockNum19551)) (interval_step (a := 19679) (b := 19807) (c := 20063) (by decide) (by decide) fastNumerator
      blockNum19679 (interval_step (a := 19807) (b := 19935) (c := 20063) (by decide) (by decide) fastNumerator
      blockNum19807 blockNum19935)))) (interval_step (a := 20063) (b := 20831) (c := 21599) (by decide) (by decide) fastNumerator
      (interval_step (a := 20063) (b := 20447) (c := 20831) (by decide) (by decide) fastNumerator
      (interval_step (a := 20063) (b := 20191) (c := 20447) (by decide) (by decide) fastNumerator
      blockNum20063 (interval_step (a := 20191) (b := 20319) (c := 20447) (by decide) (by decide) fastNumerator
      blockNum20191 blockNum20319)) (interval_step (a := 20447) (b := 20575) (c := 20831) (by decide) (by decide) fastNumerator
      blockNum20447 (interval_step (a := 20575) (b := 20703) (c := 20831) (by decide) (by decide) fastNumerator
      blockNum20575 blockNum20703))) (interval_step (a := 20831) (b := 21215) (c := 21599) (by decide) (by decide) fastNumerator
      (interval_step (a := 20831) (b := 20959) (c := 21215) (by decide) (by decide) fastNumerator
      blockNum20831 (interval_step (a := 20959) (b := 21087) (c := 21215) (by decide) (by decide) fastNumerator
      blockNum20959 blockNum21087)) (interval_step (a := 21215) (b := 21343) (c := 21599) (by decide) (by decide) fastNumerator
      blockNum21215 (interval_step (a := 21343) (b := 21471) (c := 21599) (by decide) (by decide) fastNumerator
      blockNum21343 blockNum21471))))) (interval_step (a := 21599) (b := 23135) (c := 24799) (by decide) (by decide) fastNumerator
      (interval_step (a := 21599) (b := 22367) (c := 23135) (by decide) (by decide) fastNumerator
      (interval_step (a := 21599) (b := 21983) (c := 22367) (by decide) (by decide) fastNumerator
      (interval_step (a := 21599) (b := 21727) (c := 21983) (by decide) (by decide) fastNumerator
      blockNum21599 (interval_step (a := 21727) (b := 21855) (c := 21983) (by decide) (by decide) fastNumerator
      blockNum21727 blockNum21855)) (interval_step (a := 21983) (b := 22111) (c := 22367) (by decide) (by decide) fastNumerator
      blockNum21983 (interval_step (a := 22111) (b := 22239) (c := 22367) (by decide) (by decide) fastNumerator
      blockNum22111 blockNum22239))) (interval_step (a := 22367) (b := 22751) (c := 23135) (by decide) (by decide) fastNumerator
      (interval_step (a := 22367) (b := 22495) (c := 22751) (by decide) (by decide) fastNumerator
      blockNum22367 (interval_step (a := 22495) (b := 22623) (c := 22751) (by decide) (by decide) fastNumerator
      blockNum22495 blockNum22623)) (interval_step (a := 22751) (b := 22879) (c := 23135) (by decide) (by decide) fastNumerator
      blockNum22751 (interval_step (a := 22879) (b := 23007) (c := 23135) (by decide) (by decide) fastNumerator
      blockNum22879 blockNum23007)))) (interval_step (a := 23135) (b := 23903) (c := 24799) (by decide) (by decide) fastNumerator
      (interval_step (a := 23135) (b := 23519) (c := 23903) (by decide) (by decide) fastNumerator
      (interval_step (a := 23135) (b := 23263) (c := 23519) (by decide) (by decide) fastNumerator
      blockNum23135 (interval_step (a := 23263) (b := 23391) (c := 23519) (by decide) (by decide) fastNumerator
      blockNum23263 blockNum23391)) (interval_step (a := 23519) (b := 23647) (c := 23903) (by decide) (by decide) fastNumerator
      blockNum23519 (interval_step (a := 23647) (b := 23775) (c := 23903) (by decide) (by decide) fastNumerator
      blockNum23647 blockNum23775))) (interval_step (a := 23903) (b := 24287) (c := 24799) (by decide) (by decide) fastNumerator
      (interval_step (a := 23903) (b := 24031) (c := 24287) (by decide) (by decide) fastNumerator
      blockNum23903 (interval_step (a := 24031) (b := 24159) (c := 24287) (by decide) (by decide) fastNumerator
      blockNum24031 blockNum24159)) (interval_step (a := 24287) (b := 24543) (c := 24799) (by decide) (by decide) fastNumerator
      (interval_step (a := 24287) (b := 24415) (c := 24543) (by decide) (by decide) fastNumerator
      blockNum24287 blockNum24415) (interval_step (a := 24543) (b := 24671) (c := 24799) (by decide) (by decide) fastNumerator
      blockNum24543 blockNum24671)))))))) (interval_step (a := 24799) (b := 37215) (c := 49254) (by decide) (by decide) fastNumerator
      (interval_step (a := 24799) (b := 30943) (c := 37215) (by decide) (by decide) fastNumerator
      (interval_step (a := 24799) (b := 27871) (c := 30943) (by decide) (by decide) fastNumerator
      (interval_step (a := 24799) (b := 26335) (c := 27871) (by decide) (by decide) fastNumerator
      (interval_step (a := 24799) (b := 25567) (c := 26335) (by decide) (by decide) fastNumerator
      (interval_step (a := 24799) (b := 25183) (c := 25567) (by decide) (by decide) fastNumerator
      (interval_step (a := 24799) (b := 24927) (c := 25183) (by decide) (by decide) fastNumerator
      blockNum24799 (interval_step (a := 24927) (b := 25055) (c := 25183) (by decide) (by decide) fastNumerator
      blockNum24927 blockNum25055)) (interval_step (a := 25183) (b := 25311) (c := 25567) (by decide) (by decide) fastNumerator
      blockNum25183 (interval_step (a := 25311) (b := 25439) (c := 25567) (by decide) (by decide) fastNumerator
      blockNum25311 blockNum25439))) (interval_step (a := 25567) (b := 25951) (c := 26335) (by decide) (by decide) fastNumerator
      (interval_step (a := 25567) (b := 25695) (c := 25951) (by decide) (by decide) fastNumerator
      blockNum25567 (interval_step (a := 25695) (b := 25823) (c := 25951) (by decide) (by decide) fastNumerator
      blockNum25695 blockNum25823)) (interval_step (a := 25951) (b := 26079) (c := 26335) (by decide) (by decide) fastNumerator
      blockNum25951 (interval_step (a := 26079) (b := 26207) (c := 26335) (by decide) (by decide) fastNumerator
      blockNum26079 blockNum26207)))) (interval_step (a := 26335) (b := 27103) (c := 27871) (by decide) (by decide) fastNumerator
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
      blockNum27615 blockNum27743))))) (interval_step (a := 27871) (b := 29407) (c := 30943) (by decide) (by decide) fastNumerator
      (interval_step (a := 27871) (b := 28639) (c := 29407) (by decide) (by decide) fastNumerator
      (interval_step (a := 27871) (b := 28255) (c := 28639) (by decide) (by decide) fastNumerator
      (interval_step (a := 27871) (b := 27999) (c := 28255) (by decide) (by decide) fastNumerator
      blockNum27871 (interval_step (a := 27999) (b := 28127) (c := 28255) (by decide) (by decide) fastNumerator
      blockNum27999 blockNum28127)) (interval_step (a := 28255) (b := 28383) (c := 28639) (by decide) (by decide) fastNumerator
      blockNum28255 (interval_step (a := 28383) (b := 28511) (c := 28639) (by decide) (by decide) fastNumerator
      blockNum28383 blockNum28511))) (interval_step (a := 28639) (b := 29023) (c := 29407) (by decide) (by decide) fastNumerator
      (interval_step (a := 28639) (b := 28767) (c := 29023) (by decide) (by decide) fastNumerator
      blockNum28639 (interval_step (a := 28767) (b := 28895) (c := 29023) (by decide) (by decide) fastNumerator
      blockNum28767 blockNum28895)) (interval_step (a := 29023) (b := 29151) (c := 29407) (by decide) (by decide) fastNumerator
      blockNum29023 (interval_step (a := 29151) (b := 29279) (c := 29407) (by decide) (by decide) fastNumerator
      blockNum29151 blockNum29279)))) (interval_step (a := 29407) (b := 30175) (c := 30943) (by decide) (by decide) fastNumerator
      (interval_step (a := 29407) (b := 29791) (c := 30175) (by decide) (by decide) fastNumerator
      (interval_step (a := 29407) (b := 29535) (c := 29791) (by decide) (by decide) fastNumerator
      blockNum29407 (interval_step (a := 29535) (b := 29663) (c := 29791) (by decide) (by decide) fastNumerator
      blockNum29535 blockNum29663)) (interval_step (a := 29791) (b := 29919) (c := 30175) (by decide) (by decide) fastNumerator
      blockNum29791 (interval_step (a := 29919) (b := 30047) (c := 30175) (by decide) (by decide) fastNumerator
      blockNum29919 blockNum30047))) (interval_step (a := 30175) (b := 30559) (c := 30943) (by decide) (by decide) fastNumerator
      (interval_step (a := 30175) (b := 30303) (c := 30559) (by decide) (by decide) fastNumerator
      blockNum30175 (interval_step (a := 30303) (b := 30431) (c := 30559) (by decide) (by decide) fastNumerator
      blockNum30303 blockNum30431)) (interval_step (a := 30559) (b := 30687) (c := 30943) (by decide) (by decide) fastNumerator
      blockNum30559 (interval_step (a := 30687) (b := 30815) (c := 30943) (by decide) (by decide) fastNumerator
      blockNum30687 blockNum30815)))))) (interval_step (a := 30943) (b := 34015) (c := 37215) (by decide) (by decide) fastNumerator
      (interval_step (a := 30943) (b := 32479) (c := 34015) (by decide) (by decide) fastNumerator
      (interval_step (a := 30943) (b := 31711) (c := 32479) (by decide) (by decide) fastNumerator
      (interval_step (a := 30943) (b := 31327) (c := 31711) (by decide) (by decide) fastNumerator
      (interval_step (a := 30943) (b := 31071) (c := 31327) (by decide) (by decide) fastNumerator
      blockNum30943 (interval_step (a := 31071) (b := 31199) (c := 31327) (by decide) (by decide) fastNumerator
      blockNum31071 blockNum31199)) (interval_step (a := 31327) (b := 31455) (c := 31711) (by decide) (by decide) fastNumerator
      blockNum31327 (interval_step (a := 31455) (b := 31583) (c := 31711) (by decide) (by decide) fastNumerator
      blockNum31455 blockNum31583))) (interval_step (a := 31711) (b := 32095) (c := 32479) (by decide) (by decide) fastNumerator
      (interval_step (a := 31711) (b := 31839) (c := 32095) (by decide) (by decide) fastNumerator
      blockNum31711 (interval_step (a := 31839) (b := 31967) (c := 32095) (by decide) (by decide) fastNumerator
      blockNum31839 blockNum31967)) (interval_step (a := 32095) (b := 32223) (c := 32479) (by decide) (by decide) fastNumerator
      blockNum32095 (interval_step (a := 32223) (b := 32351) (c := 32479) (by decide) (by decide) fastNumerator
      blockNum32223 blockNum32351)))) (interval_step (a := 32479) (b := 33247) (c := 34015) (by decide) (by decide) fastNumerator
      (interval_step (a := 32479) (b := 32863) (c := 33247) (by decide) (by decide) fastNumerator
      (interval_step (a := 32479) (b := 32607) (c := 32863) (by decide) (by decide) fastNumerator
      blockNum32479 (interval_step (a := 32607) (b := 32735) (c := 32863) (by decide) (by decide) fastNumerator
      blockNum32607 blockNum32735)) (interval_step (a := 32863) (b := 32991) (c := 33247) (by decide) (by decide) fastNumerator
      blockNum32863 (interval_step (a := 32991) (b := 33119) (c := 33247) (by decide) (by decide) fastNumerator
      blockNum32991 blockNum33119))) (interval_step (a := 33247) (b := 33631) (c := 34015) (by decide) (by decide) fastNumerator
      (interval_step (a := 33247) (b := 33375) (c := 33631) (by decide) (by decide) fastNumerator
      blockNum33247 (interval_step (a := 33375) (b := 33503) (c := 33631) (by decide) (by decide) fastNumerator
      blockNum33375 blockNum33503)) (interval_step (a := 33631) (b := 33759) (c := 34015) (by decide) (by decide) fastNumerator
      blockNum33631 (interval_step (a := 33759) (b := 33887) (c := 34015) (by decide) (by decide) fastNumerator
      blockNum33759 blockNum33887))))) (interval_step (a := 34015) (b := 35551) (c := 37215) (by decide) (by decide) fastNumerator
      (interval_step (a := 34015) (b := 34783) (c := 35551) (by decide) (by decide) fastNumerator
      (interval_step (a := 34015) (b := 34399) (c := 34783) (by decide) (by decide) fastNumerator
      (interval_step (a := 34015) (b := 34143) (c := 34399) (by decide) (by decide) fastNumerator
      blockNum34015 (interval_step (a := 34143) (b := 34271) (c := 34399) (by decide) (by decide) fastNumerator
      blockNum34143 blockNum34271)) (interval_step (a := 34399) (b := 34527) (c := 34783) (by decide) (by decide) fastNumerator
      blockNum34399 (interval_step (a := 34527) (b := 34655) (c := 34783) (by decide) (by decide) fastNumerator
      blockNum34527 blockNum34655))) (interval_step (a := 34783) (b := 35167) (c := 35551) (by decide) (by decide) fastNumerator
      (interval_step (a := 34783) (b := 34911) (c := 35167) (by decide) (by decide) fastNumerator
      blockNum34783 (interval_step (a := 34911) (b := 35039) (c := 35167) (by decide) (by decide) fastNumerator
      blockNum34911 blockNum35039)) (interval_step (a := 35167) (b := 35295) (c := 35551) (by decide) (by decide) fastNumerator
      blockNum35167 (interval_step (a := 35295) (b := 35423) (c := 35551) (by decide) (by decide) fastNumerator
      blockNum35295 blockNum35423)))) (interval_step (a := 35551) (b := 36319) (c := 37215) (by decide) (by decide) fastNumerator
      (interval_step (a := 35551) (b := 35935) (c := 36319) (by decide) (by decide) fastNumerator
      (interval_step (a := 35551) (b := 35679) (c := 35935) (by decide) (by decide) fastNumerator
      blockNum35551 (interval_step (a := 35679) (b := 35807) (c := 35935) (by decide) (by decide) fastNumerator
      blockNum35679 blockNum35807)) (interval_step (a := 35935) (b := 36063) (c := 36319) (by decide) (by decide) fastNumerator
      blockNum35935 (interval_step (a := 36063) (b := 36191) (c := 36319) (by decide) (by decide) fastNumerator
      blockNum36063 blockNum36191))) (interval_step (a := 36319) (b := 36703) (c := 37215) (by decide) (by decide) fastNumerator
      (interval_step (a := 36319) (b := 36447) (c := 36703) (by decide) (by decide) fastNumerator
      blockNum36319 (interval_step (a := 36447) (b := 36575) (c := 36703) (by decide) (by decide) fastNumerator
      blockNum36447 blockNum36575)) (interval_step (a := 36703) (b := 36959) (c := 37215) (by decide) (by decide) fastNumerator
      (interval_step (a := 36703) (b := 36831) (c := 36959) (by decide) (by decide) fastNumerator
      blockNum36703 blockNum36831) (interval_step (a := 36959) (b := 37087) (c := 37215) (by decide) (by decide) fastNumerator
      blockNum36959 blockNum37087))))))) (interval_step (a := 37215) (b := 43359) (c := 49254) (by decide) (by decide) fastNumerator
      (interval_step (a := 37215) (b := 40287) (c := 43359) (by decide) (by decide) fastNumerator
      (interval_step (a := 37215) (b := 38751) (c := 40287) (by decide) (by decide) fastNumerator
      (interval_step (a := 37215) (b := 37983) (c := 38751) (by decide) (by decide) fastNumerator
      (interval_step (a := 37215) (b := 37599) (c := 37983) (by decide) (by decide) fastNumerator
      (interval_step (a := 37215) (b := 37343) (c := 37599) (by decide) (by decide) fastNumerator
      blockNum37215 (interval_step (a := 37343) (b := 37471) (c := 37599) (by decide) (by decide) fastNumerator
      blockNum37343 blockNum37471)) (interval_step (a := 37599) (b := 37727) (c := 37983) (by decide) (by decide) fastNumerator
      blockNum37599 (interval_step (a := 37727) (b := 37855) (c := 37983) (by decide) (by decide) fastNumerator
      blockNum37727 blockNum37855))) (interval_step (a := 37983) (b := 38367) (c := 38751) (by decide) (by decide) fastNumerator
      (interval_step (a := 37983) (b := 38111) (c := 38367) (by decide) (by decide) fastNumerator
      blockNum37983 (interval_step (a := 38111) (b := 38239) (c := 38367) (by decide) (by decide) fastNumerator
      blockNum38111 blockNum38239)) (interval_step (a := 38367) (b := 38495) (c := 38751) (by decide) (by decide) fastNumerator
      blockNum38367 (interval_step (a := 38495) (b := 38623) (c := 38751) (by decide) (by decide) fastNumerator
      blockNum38495 blockNum38623)))) (interval_step (a := 38751) (b := 39519) (c := 40287) (by decide) (by decide) fastNumerator
      (interval_step (a := 38751) (b := 39135) (c := 39519) (by decide) (by decide) fastNumerator
      (interval_step (a := 38751) (b := 38879) (c := 39135) (by decide) (by decide) fastNumerator
      blockNum38751 (interval_step (a := 38879) (b := 39007) (c := 39135) (by decide) (by decide) fastNumerator
      blockNum38879 blockNum39007)) (interval_step (a := 39135) (b := 39263) (c := 39519) (by decide) (by decide) fastNumerator
      blockNum39135 (interval_step (a := 39263) (b := 39391) (c := 39519) (by decide) (by decide) fastNumerator
      blockNum39263 blockNum39391))) (interval_step (a := 39519) (b := 39903) (c := 40287) (by decide) (by decide) fastNumerator
      (interval_step (a := 39519) (b := 39647) (c := 39903) (by decide) (by decide) fastNumerator
      blockNum39519 (interval_step (a := 39647) (b := 39775) (c := 39903) (by decide) (by decide) fastNumerator
      blockNum39647 blockNum39775)) (interval_step (a := 39903) (b := 40031) (c := 40287) (by decide) (by decide) fastNumerator
      blockNum39903 (interval_step (a := 40031) (b := 40159) (c := 40287) (by decide) (by decide) fastNumerator
      blockNum40031 blockNum40159))))) (interval_step (a := 40287) (b := 41823) (c := 43359) (by decide) (by decide) fastNumerator
      (interval_step (a := 40287) (b := 41055) (c := 41823) (by decide) (by decide) fastNumerator
      (interval_step (a := 40287) (b := 40671) (c := 41055) (by decide) (by decide) fastNumerator
      (interval_step (a := 40287) (b := 40415) (c := 40671) (by decide) (by decide) fastNumerator
      blockNum40287 (interval_step (a := 40415) (b := 40543) (c := 40671) (by decide) (by decide) fastNumerator
      blockNum40415 blockNum40543)) (interval_step (a := 40671) (b := 40799) (c := 41055) (by decide) (by decide) fastNumerator
      blockNum40671 (interval_step (a := 40799) (b := 40927) (c := 41055) (by decide) (by decide) fastNumerator
      blockNum40799 blockNum40927))) (interval_step (a := 41055) (b := 41439) (c := 41823) (by decide) (by decide) fastNumerator
      (interval_step (a := 41055) (b := 41183) (c := 41439) (by decide) (by decide) fastNumerator
      blockNum41055 (interval_step (a := 41183) (b := 41311) (c := 41439) (by decide) (by decide) fastNumerator
      blockNum41183 blockNum41311)) (interval_step (a := 41439) (b := 41567) (c := 41823) (by decide) (by decide) fastNumerator
      blockNum41439 (interval_step (a := 41567) (b := 41695) (c := 41823) (by decide) (by decide) fastNumerator
      blockNum41567 blockNum41695)))) (interval_step (a := 41823) (b := 42591) (c := 43359) (by decide) (by decide) fastNumerator
      (interval_step (a := 41823) (b := 42207) (c := 42591) (by decide) (by decide) fastNumerator
      (interval_step (a := 41823) (b := 41951) (c := 42207) (by decide) (by decide) fastNumerator
      blockNum41823 (interval_step (a := 41951) (b := 42079) (c := 42207) (by decide) (by decide) fastNumerator
      blockNum41951 blockNum42079)) (interval_step (a := 42207) (b := 42335) (c := 42591) (by decide) (by decide) fastNumerator
      blockNum42207 (interval_step (a := 42335) (b := 42463) (c := 42591) (by decide) (by decide) fastNumerator
      blockNum42335 blockNum42463))) (interval_step (a := 42591) (b := 42975) (c := 43359) (by decide) (by decide) fastNumerator
      (interval_step (a := 42591) (b := 42719) (c := 42975) (by decide) (by decide) fastNumerator
      blockNum42591 (interval_step (a := 42719) (b := 42847) (c := 42975) (by decide) (by decide) fastNumerator
      blockNum42719 blockNum42847)) (interval_step (a := 42975) (b := 43103) (c := 43359) (by decide) (by decide) fastNumerator
      blockNum42975 (interval_step (a := 43103) (b := 43231) (c := 43359) (by decide) (by decide) fastNumerator
      blockNum43103 blockNum43231)))))) (interval_step (a := 43359) (b := 46431) (c := 49254) (by decide) (by decide) fastNumerator
      (interval_step (a := 43359) (b := 44895) (c := 46431) (by decide) (by decide) fastNumerator
      (interval_step (a := 43359) (b := 44127) (c := 44895) (by decide) (by decide) fastNumerator
      (interval_step (a := 43359) (b := 43743) (c := 44127) (by decide) (by decide) fastNumerator
      (interval_step (a := 43359) (b := 43487) (c := 43743) (by decide) (by decide) fastNumerator
      blockNum43359 (interval_step (a := 43487) (b := 43615) (c := 43743) (by decide) (by decide) fastNumerator
      blockNum43487 blockNum43615)) (interval_step (a := 43743) (b := 43871) (c := 44127) (by decide) (by decide) fastNumerator
      blockNum43743 (interval_step (a := 43871) (b := 43999) (c := 44127) (by decide) (by decide) fastNumerator
      blockNum43871 blockNum43999))) (interval_step (a := 44127) (b := 44511) (c := 44895) (by decide) (by decide) fastNumerator
      (interval_step (a := 44127) (b := 44255) (c := 44511) (by decide) (by decide) fastNumerator
      blockNum44127 (interval_step (a := 44255) (b := 44383) (c := 44511) (by decide) (by decide) fastNumerator
      blockNum44255 blockNum44383)) (interval_step (a := 44511) (b := 44639) (c := 44895) (by decide) (by decide) fastNumerator
      blockNum44511 (interval_step (a := 44639) (b := 44767) (c := 44895) (by decide) (by decide) fastNumerator
      blockNum44639 blockNum44767)))) (interval_step (a := 44895) (b := 45663) (c := 46431) (by decide) (by decide) fastNumerator
      (interval_step (a := 44895) (b := 45279) (c := 45663) (by decide) (by decide) fastNumerator
      (interval_step (a := 44895) (b := 45023) (c := 45279) (by decide) (by decide) fastNumerator
      blockNum44895 (interval_step (a := 45023) (b := 45151) (c := 45279) (by decide) (by decide) fastNumerator
      blockNum45023 blockNum45151)) (interval_step (a := 45279) (b := 45407) (c := 45663) (by decide) (by decide) fastNumerator
      blockNum45279 (interval_step (a := 45407) (b := 45535) (c := 45663) (by decide) (by decide) fastNumerator
      blockNum45407 blockNum45535))) (interval_step (a := 45663) (b := 46047) (c := 46431) (by decide) (by decide) fastNumerator
      (interval_step (a := 45663) (b := 45791) (c := 46047) (by decide) (by decide) fastNumerator
      blockNum45663 (interval_step (a := 45791) (b := 45919) (c := 46047) (by decide) (by decide) fastNumerator
      blockNum45791 blockNum45919)) (interval_step (a := 46047) (b := 46175) (c := 46431) (by decide) (by decide) fastNumerator
      blockNum46047 (interval_step (a := 46175) (b := 46303) (c := 46431) (by decide) (by decide) fastNumerator
      blockNum46175 blockNum46303))))) (interval_step (a := 46431) (b := 47796) (c := 49254) (by decide) (by decide) fastNumerator
      (interval_step (a := 46431) (b := 47028) (c := 47796) (by decide) (by decide) fastNumerator
      (interval_step (a := 46431) (b := 46644) (c := 47028) (by decide) (by decide) fastNumerator
      (interval_step (a := 46431) (b := 46559) (c := 46644) (by decide) (by decide) fastNumerator
      blockNum46431 (interval_step (a := 46559) (b := 46643) (c := 46644) (by decide) (by decide) fastNumerator
      blockNum46559 blockNum46643)) (interval_step (a := 46644) (b := 46772) (c := 47028) (by decide) (by decide) fastNumerator
      blockNum46644 (interval_step (a := 46772) (b := 46900) (c := 47028) (by decide) (by decide) fastNumerator
      blockNum46772 blockNum46900))) (interval_step (a := 47028) (b := 47412) (c := 47796) (by decide) (by decide) fastNumerator
      (interval_step (a := 47028) (b := 47156) (c := 47412) (by decide) (by decide) fastNumerator
      blockNum47028 (interval_step (a := 47156) (b := 47284) (c := 47412) (by decide) (by decide) fastNumerator
      blockNum47156 blockNum47284)) (interval_step (a := 47412) (b := 47540) (c := 47796) (by decide) (by decide) fastNumerator
      blockNum47412 (interval_step (a := 47540) (b := 47668) (c := 47796) (by decide) (by decide) fastNumerator
      blockNum47540 blockNum47668)))) (interval_step (a := 47796) (b := 48564) (c := 49254) (by decide) (by decide) fastNumerator
      (interval_step (a := 47796) (b := 48180) (c := 48564) (by decide) (by decide) fastNumerator
      (interval_step (a := 47796) (b := 47924) (c := 48180) (by decide) (by decide) fastNumerator
      blockNum47796 (interval_step (a := 47924) (b := 48052) (c := 48180) (by decide) (by decide) fastNumerator
      blockNum47924 blockNum48052)) (interval_step (a := 48180) (b := 48308) (c := 48564) (by decide) (by decide) fastNumerator
      blockNum48180 (interval_step (a := 48308) (b := 48436) (c := 48564) (by decide) (by decide) fastNumerator
      blockNum48308 blockNum48436))) (interval_step (a := 48564) (b := 48948) (c := 49254) (by decide) (by decide) fastNumerator
      (interval_step (a := 48564) (b := 48692) (c := 48948) (by decide) (by decide) fastNumerator
      blockNum48564 (interval_step (a := 48692) (b := 48820) (c := 48948) (by decide) (by decide) fastNumerator
      blockNum48692 blockNum48820)) (interval_step (a := 48948) (b := 49204) (c := 49254) (by decide) (by decide) fastNumerator
      (interval_step (a := 48948) (b := 49076) (c := 49204) (by decide) (by decide) fastNumerator
      blockNum48948 blockNum49076) (interval_step (a := 49204) (b := 49253) (c := 49254) (by decide) (by decide) fastNumerator
      blockNum49204 blockNum49253))))))))), (interval_step (a := 211) (b := 24799) (c := 49254) (by decide) (by decide) fastDenominator
      (interval_step (a := 211) (b := 12383) (c := 24799) (by decide) (by decide) fastDenominator
      (interval_step (a := 211) (b := 6239) (c := 12383) (by decide) (by decide) fastDenominator
      (interval_step (a := 211) (b := 3167) (c := 6239) (by decide) (by decide) fastDenominator
      (interval_step (a := 211) (b := 1631) (c := 3167) (by decide) (by decide) fastDenominator
      (interval_step (a := 211) (b := 863) (c := 1631) (by decide) (by decide) fastDenominator
      (interval_step (a := 211) (b := 479) (c := 863) (by decide) (by decide) fastDenominator
      (interval_step (a := 211) (b := 223) (c := 479) (by decide) (by decide) fastDenominator
      blockDen211 (interval_step (a := 223) (b := 351) (c := 479) (by decide) (by decide) fastDenominator
      blockDen223 blockDen351)) (interval_step (a := 479) (b := 607) (c := 863) (by decide) (by decide) fastDenominator
      blockDen479 (interval_step (a := 607) (b := 735) (c := 863) (by decide) (by decide) fastDenominator
      blockDen607 blockDen735))) (interval_step (a := 863) (b := 1247) (c := 1631) (by decide) (by decide) fastDenominator
      (interval_step (a := 863) (b := 991) (c := 1247) (by decide) (by decide) fastDenominator
      blockDen863 (interval_step (a := 991) (b := 1119) (c := 1247) (by decide) (by decide) fastDenominator
      blockDen991 blockDen1119)) (interval_step (a := 1247) (b := 1375) (c := 1631) (by decide) (by decide) fastDenominator
      blockDen1247 (interval_step (a := 1375) (b := 1503) (c := 1631) (by decide) (by decide) fastDenominator
      blockDen1375 blockDen1503)))) (interval_step (a := 1631) (b := 2399) (c := 3167) (by decide) (by decide) fastDenominator
      (interval_step (a := 1631) (b := 2015) (c := 2399) (by decide) (by decide) fastDenominator
      (interval_step (a := 1631) (b := 1759) (c := 2015) (by decide) (by decide) fastDenominator
      blockDen1631 (interval_step (a := 1759) (b := 1887) (c := 2015) (by decide) (by decide) fastDenominator
      blockDen1759 blockDen1887)) (interval_step (a := 2015) (b := 2143) (c := 2399) (by decide) (by decide) fastDenominator
      blockDen2015 (interval_step (a := 2143) (b := 2271) (c := 2399) (by decide) (by decide) fastDenominator
      blockDen2143 blockDen2271))) (interval_step (a := 2399) (b := 2783) (c := 3167) (by decide) (by decide) fastDenominator
      (interval_step (a := 2399) (b := 2527) (c := 2783) (by decide) (by decide) fastDenominator
      blockDen2399 (interval_step (a := 2527) (b := 2655) (c := 2783) (by decide) (by decide) fastDenominator
      blockDen2527 blockDen2655)) (interval_step (a := 2783) (b := 2911) (c := 3167) (by decide) (by decide) fastDenominator
      blockDen2783 (interval_step (a := 2911) (b := 3039) (c := 3167) (by decide) (by decide) fastDenominator
      blockDen2911 blockDen3039))))) (interval_step (a := 3167) (b := 4703) (c := 6239) (by decide) (by decide) fastDenominator
      (interval_step (a := 3167) (b := 3935) (c := 4703) (by decide) (by decide) fastDenominator
      (interval_step (a := 3167) (b := 3551) (c := 3935) (by decide) (by decide) fastDenominator
      (interval_step (a := 3167) (b := 3295) (c := 3551) (by decide) (by decide) fastDenominator
      blockDen3167 (interval_step (a := 3295) (b := 3423) (c := 3551) (by decide) (by decide) fastDenominator
      blockDen3295 blockDen3423)) (interval_step (a := 3551) (b := 3679) (c := 3935) (by decide) (by decide) fastDenominator
      blockDen3551 (interval_step (a := 3679) (b := 3807) (c := 3935) (by decide) (by decide) fastDenominator
      blockDen3679 blockDen3807))) (interval_step (a := 3935) (b := 4319) (c := 4703) (by decide) (by decide) fastDenominator
      (interval_step (a := 3935) (b := 4063) (c := 4319) (by decide) (by decide) fastDenominator
      blockDen3935 (interval_step (a := 4063) (b := 4191) (c := 4319) (by decide) (by decide) fastDenominator
      blockDen4063 blockDen4191)) (interval_step (a := 4319) (b := 4447) (c := 4703) (by decide) (by decide) fastDenominator
      blockDen4319 (interval_step (a := 4447) (b := 4575) (c := 4703) (by decide) (by decide) fastDenominator
      blockDen4447 blockDen4575)))) (interval_step (a := 4703) (b := 5471) (c := 6239) (by decide) (by decide) fastDenominator
      (interval_step (a := 4703) (b := 5087) (c := 5471) (by decide) (by decide) fastDenominator
      (interval_step (a := 4703) (b := 4831) (c := 5087) (by decide) (by decide) fastDenominator
      blockDen4703 (interval_step (a := 4831) (b := 4959) (c := 5087) (by decide) (by decide) fastDenominator
      blockDen4831 blockDen4959)) (interval_step (a := 5087) (b := 5215) (c := 5471) (by decide) (by decide) fastDenominator
      blockDen5087 (interval_step (a := 5215) (b := 5343) (c := 5471) (by decide) (by decide) fastDenominator
      blockDen5215 blockDen5343))) (interval_step (a := 5471) (b := 5855) (c := 6239) (by decide) (by decide) fastDenominator
      (interval_step (a := 5471) (b := 5599) (c := 5855) (by decide) (by decide) fastDenominator
      blockDen5471 (interval_step (a := 5599) (b := 5727) (c := 5855) (by decide) (by decide) fastDenominator
      blockDen5599 blockDen5727)) (interval_step (a := 5855) (b := 5983) (c := 6239) (by decide) (by decide) fastDenominator
      blockDen5855 (interval_step (a := 5983) (b := 6111) (c := 6239) (by decide) (by decide) fastDenominator
      blockDen5983 blockDen6111)))))) (interval_step (a := 6239) (b := 9311) (c := 12383) (by decide) (by decide) fastDenominator
      (interval_step (a := 6239) (b := 7775) (c := 9311) (by decide) (by decide) fastDenominator
      (interval_step (a := 6239) (b := 7007) (c := 7775) (by decide) (by decide) fastDenominator
      (interval_step (a := 6239) (b := 6623) (c := 7007) (by decide) (by decide) fastDenominator
      (interval_step (a := 6239) (b := 6367) (c := 6623) (by decide) (by decide) fastDenominator
      blockDen6239 (interval_step (a := 6367) (b := 6495) (c := 6623) (by decide) (by decide) fastDenominator
      blockDen6367 blockDen6495)) (interval_step (a := 6623) (b := 6751) (c := 7007) (by decide) (by decide) fastDenominator
      blockDen6623 (interval_step (a := 6751) (b := 6879) (c := 7007) (by decide) (by decide) fastDenominator
      blockDen6751 blockDen6879))) (interval_step (a := 7007) (b := 7391) (c := 7775) (by decide) (by decide) fastDenominator
      (interval_step (a := 7007) (b := 7135) (c := 7391) (by decide) (by decide) fastDenominator
      blockDen7007 (interval_step (a := 7135) (b := 7263) (c := 7391) (by decide) (by decide) fastDenominator
      blockDen7135 blockDen7263)) (interval_step (a := 7391) (b := 7519) (c := 7775) (by decide) (by decide) fastDenominator
      blockDen7391 (interval_step (a := 7519) (b := 7647) (c := 7775) (by decide) (by decide) fastDenominator
      blockDen7519 blockDen7647)))) (interval_step (a := 7775) (b := 8543) (c := 9311) (by decide) (by decide) fastDenominator
      (interval_step (a := 7775) (b := 8159) (c := 8543) (by decide) (by decide) fastDenominator
      (interval_step (a := 7775) (b := 7903) (c := 8159) (by decide) (by decide) fastDenominator
      blockDen7775 (interval_step (a := 7903) (b := 8031) (c := 8159) (by decide) (by decide) fastDenominator
      blockDen7903 blockDen8031)) (interval_step (a := 8159) (b := 8287) (c := 8543) (by decide) (by decide) fastDenominator
      blockDen8159 (interval_step (a := 8287) (b := 8415) (c := 8543) (by decide) (by decide) fastDenominator
      blockDen8287 blockDen8415))) (interval_step (a := 8543) (b := 8927) (c := 9311) (by decide) (by decide) fastDenominator
      (interval_step (a := 8543) (b := 8671) (c := 8927) (by decide) (by decide) fastDenominator
      blockDen8543 (interval_step (a := 8671) (b := 8799) (c := 8927) (by decide) (by decide) fastDenominator
      blockDen8671 blockDen8799)) (interval_step (a := 8927) (b := 9055) (c := 9311) (by decide) (by decide) fastDenominator
      blockDen8927 (interval_step (a := 9055) (b := 9183) (c := 9311) (by decide) (by decide) fastDenominator
      blockDen9055 blockDen9183))))) (interval_step (a := 9311) (b := 10847) (c := 12383) (by decide) (by decide) fastDenominator
      (interval_step (a := 9311) (b := 10079) (c := 10847) (by decide) (by decide) fastDenominator
      (interval_step (a := 9311) (b := 9695) (c := 10079) (by decide) (by decide) fastDenominator
      (interval_step (a := 9311) (b := 9439) (c := 9695) (by decide) (by decide) fastDenominator
      blockDen9311 (interval_step (a := 9439) (b := 9567) (c := 9695) (by decide) (by decide) fastDenominator
      blockDen9439 blockDen9567)) (interval_step (a := 9695) (b := 9823) (c := 10079) (by decide) (by decide) fastDenominator
      blockDen9695 (interval_step (a := 9823) (b := 9951) (c := 10079) (by decide) (by decide) fastDenominator
      blockDen9823 blockDen9951))) (interval_step (a := 10079) (b := 10463) (c := 10847) (by decide) (by decide) fastDenominator
      (interval_step (a := 10079) (b := 10207) (c := 10463) (by decide) (by decide) fastDenominator
      blockDen10079 (interval_step (a := 10207) (b := 10335) (c := 10463) (by decide) (by decide) fastDenominator
      blockDen10207 blockDen10335)) (interval_step (a := 10463) (b := 10591) (c := 10847) (by decide) (by decide) fastDenominator
      blockDen10463 (interval_step (a := 10591) (b := 10719) (c := 10847) (by decide) (by decide) fastDenominator
      blockDen10591 blockDen10719)))) (interval_step (a := 10847) (b := 11615) (c := 12383) (by decide) (by decide) fastDenominator
      (interval_step (a := 10847) (b := 11231) (c := 11615) (by decide) (by decide) fastDenominator
      (interval_step (a := 10847) (b := 10975) (c := 11231) (by decide) (by decide) fastDenominator
      blockDen10847 (interval_step (a := 10975) (b := 11103) (c := 11231) (by decide) (by decide) fastDenominator
      blockDen10975 blockDen11103)) (interval_step (a := 11231) (b := 11359) (c := 11615) (by decide) (by decide) fastDenominator
      blockDen11231 (interval_step (a := 11359) (b := 11487) (c := 11615) (by decide) (by decide) fastDenominator
      blockDen11359 blockDen11487))) (interval_step (a := 11615) (b := 11999) (c := 12383) (by decide) (by decide) fastDenominator
      (interval_step (a := 11615) (b := 11743) (c := 11999) (by decide) (by decide) fastDenominator
      blockDen11615 (interval_step (a := 11743) (b := 11871) (c := 11999) (by decide) (by decide) fastDenominator
      blockDen11743 blockDen11871)) (interval_step (a := 11999) (b := 12127) (c := 12383) (by decide) (by decide) fastDenominator
      blockDen11999 (interval_step (a := 12127) (b := 12255) (c := 12383) (by decide) (by decide) fastDenominator
      blockDen12127 blockDen12255))))))) (interval_step (a := 12383) (b := 18527) (c := 24799) (by decide) (by decide) fastDenominator
      (interval_step (a := 12383) (b := 15455) (c := 18527) (by decide) (by decide) fastDenominator
      (interval_step (a := 12383) (b := 13919) (c := 15455) (by decide) (by decide) fastDenominator
      (interval_step (a := 12383) (b := 13151) (c := 13919) (by decide) (by decide) fastDenominator
      (interval_step (a := 12383) (b := 12767) (c := 13151) (by decide) (by decide) fastDenominator
      (interval_step (a := 12383) (b := 12511) (c := 12767) (by decide) (by decide) fastDenominator
      blockDen12383 (interval_step (a := 12511) (b := 12639) (c := 12767) (by decide) (by decide) fastDenominator
      blockDen12511 blockDen12639)) (interval_step (a := 12767) (b := 12895) (c := 13151) (by decide) (by decide) fastDenominator
      blockDen12767 (interval_step (a := 12895) (b := 13023) (c := 13151) (by decide) (by decide) fastDenominator
      blockDen12895 blockDen13023))) (interval_step (a := 13151) (b := 13535) (c := 13919) (by decide) (by decide) fastDenominator
      (interval_step (a := 13151) (b := 13279) (c := 13535) (by decide) (by decide) fastDenominator
      blockDen13151 (interval_step (a := 13279) (b := 13407) (c := 13535) (by decide) (by decide) fastDenominator
      blockDen13279 blockDen13407)) (interval_step (a := 13535) (b := 13663) (c := 13919) (by decide) (by decide) fastDenominator
      blockDen13535 (interval_step (a := 13663) (b := 13791) (c := 13919) (by decide) (by decide) fastDenominator
      blockDen13663 blockDen13791)))) (interval_step (a := 13919) (b := 14687) (c := 15455) (by decide) (by decide) fastDenominator
      (interval_step (a := 13919) (b := 14303) (c := 14687) (by decide) (by decide) fastDenominator
      (interval_step (a := 13919) (b := 14047) (c := 14303) (by decide) (by decide) fastDenominator
      blockDen13919 (interval_step (a := 14047) (b := 14175) (c := 14303) (by decide) (by decide) fastDenominator
      blockDen14047 blockDen14175)) (interval_step (a := 14303) (b := 14431) (c := 14687) (by decide) (by decide) fastDenominator
      blockDen14303 (interval_step (a := 14431) (b := 14559) (c := 14687) (by decide) (by decide) fastDenominator
      blockDen14431 blockDen14559))) (interval_step (a := 14687) (b := 15071) (c := 15455) (by decide) (by decide) fastDenominator
      (interval_step (a := 14687) (b := 14815) (c := 15071) (by decide) (by decide) fastDenominator
      blockDen14687 (interval_step (a := 14815) (b := 14943) (c := 15071) (by decide) (by decide) fastDenominator
      blockDen14815 blockDen14943)) (interval_step (a := 15071) (b := 15199) (c := 15455) (by decide) (by decide) fastDenominator
      blockDen15071 (interval_step (a := 15199) (b := 15327) (c := 15455) (by decide) (by decide) fastDenominator
      blockDen15199 blockDen15327))))) (interval_step (a := 15455) (b := 16991) (c := 18527) (by decide) (by decide) fastDenominator
      (interval_step (a := 15455) (b := 16223) (c := 16991) (by decide) (by decide) fastDenominator
      (interval_step (a := 15455) (b := 15839) (c := 16223) (by decide) (by decide) fastDenominator
      (interval_step (a := 15455) (b := 15583) (c := 15839) (by decide) (by decide) fastDenominator
      blockDen15455 (interval_step (a := 15583) (b := 15711) (c := 15839) (by decide) (by decide) fastDenominator
      blockDen15583 blockDen15711)) (interval_step (a := 15839) (b := 15967) (c := 16223) (by decide) (by decide) fastDenominator
      blockDen15839 (interval_step (a := 15967) (b := 16095) (c := 16223) (by decide) (by decide) fastDenominator
      blockDen15967 blockDen16095))) (interval_step (a := 16223) (b := 16607) (c := 16991) (by decide) (by decide) fastDenominator
      (interval_step (a := 16223) (b := 16351) (c := 16607) (by decide) (by decide) fastDenominator
      blockDen16223 (interval_step (a := 16351) (b := 16479) (c := 16607) (by decide) (by decide) fastDenominator
      blockDen16351 blockDen16479)) (interval_step (a := 16607) (b := 16735) (c := 16991) (by decide) (by decide) fastDenominator
      blockDen16607 (interval_step (a := 16735) (b := 16863) (c := 16991) (by decide) (by decide) fastDenominator
      blockDen16735 blockDen16863)))) (interval_step (a := 16991) (b := 17759) (c := 18527) (by decide) (by decide) fastDenominator
      (interval_step (a := 16991) (b := 17375) (c := 17759) (by decide) (by decide) fastDenominator
      (interval_step (a := 16991) (b := 17119) (c := 17375) (by decide) (by decide) fastDenominator
      blockDen16991 (interval_step (a := 17119) (b := 17247) (c := 17375) (by decide) (by decide) fastDenominator
      blockDen17119 blockDen17247)) (interval_step (a := 17375) (b := 17503) (c := 17759) (by decide) (by decide) fastDenominator
      blockDen17375 (interval_step (a := 17503) (b := 17631) (c := 17759) (by decide) (by decide) fastDenominator
      blockDen17503 blockDen17631))) (interval_step (a := 17759) (b := 18143) (c := 18527) (by decide) (by decide) fastDenominator
      (interval_step (a := 17759) (b := 17887) (c := 18143) (by decide) (by decide) fastDenominator
      blockDen17759 (interval_step (a := 17887) (b := 18015) (c := 18143) (by decide) (by decide) fastDenominator
      blockDen17887 blockDen18015)) (interval_step (a := 18143) (b := 18271) (c := 18527) (by decide) (by decide) fastDenominator
      blockDen18143 (interval_step (a := 18271) (b := 18399) (c := 18527) (by decide) (by decide) fastDenominator
      blockDen18271 blockDen18399)))))) (interval_step (a := 18527) (b := 21599) (c := 24799) (by decide) (by decide) fastDenominator
      (interval_step (a := 18527) (b := 20063) (c := 21599) (by decide) (by decide) fastDenominator
      (interval_step (a := 18527) (b := 19295) (c := 20063) (by decide) (by decide) fastDenominator
      (interval_step (a := 18527) (b := 18911) (c := 19295) (by decide) (by decide) fastDenominator
      (interval_step (a := 18527) (b := 18655) (c := 18911) (by decide) (by decide) fastDenominator
      blockDen18527 (interval_step (a := 18655) (b := 18783) (c := 18911) (by decide) (by decide) fastDenominator
      blockDen18655 blockDen18783)) (interval_step (a := 18911) (b := 19039) (c := 19295) (by decide) (by decide) fastDenominator
      blockDen18911 (interval_step (a := 19039) (b := 19167) (c := 19295) (by decide) (by decide) fastDenominator
      blockDen19039 blockDen19167))) (interval_step (a := 19295) (b := 19679) (c := 20063) (by decide) (by decide) fastDenominator
      (interval_step (a := 19295) (b := 19423) (c := 19679) (by decide) (by decide) fastDenominator
      blockDen19295 (interval_step (a := 19423) (b := 19551) (c := 19679) (by decide) (by decide) fastDenominator
      blockDen19423 blockDen19551)) (interval_step (a := 19679) (b := 19807) (c := 20063) (by decide) (by decide) fastDenominator
      blockDen19679 (interval_step (a := 19807) (b := 19935) (c := 20063) (by decide) (by decide) fastDenominator
      blockDen19807 blockDen19935)))) (interval_step (a := 20063) (b := 20831) (c := 21599) (by decide) (by decide) fastDenominator
      (interval_step (a := 20063) (b := 20447) (c := 20831) (by decide) (by decide) fastDenominator
      (interval_step (a := 20063) (b := 20191) (c := 20447) (by decide) (by decide) fastDenominator
      blockDen20063 (interval_step (a := 20191) (b := 20319) (c := 20447) (by decide) (by decide) fastDenominator
      blockDen20191 blockDen20319)) (interval_step (a := 20447) (b := 20575) (c := 20831) (by decide) (by decide) fastDenominator
      blockDen20447 (interval_step (a := 20575) (b := 20703) (c := 20831) (by decide) (by decide) fastDenominator
      blockDen20575 blockDen20703))) (interval_step (a := 20831) (b := 21215) (c := 21599) (by decide) (by decide) fastDenominator
      (interval_step (a := 20831) (b := 20959) (c := 21215) (by decide) (by decide) fastDenominator
      blockDen20831 (interval_step (a := 20959) (b := 21087) (c := 21215) (by decide) (by decide) fastDenominator
      blockDen20959 blockDen21087)) (interval_step (a := 21215) (b := 21343) (c := 21599) (by decide) (by decide) fastDenominator
      blockDen21215 (interval_step (a := 21343) (b := 21471) (c := 21599) (by decide) (by decide) fastDenominator
      blockDen21343 blockDen21471))))) (interval_step (a := 21599) (b := 23135) (c := 24799) (by decide) (by decide) fastDenominator
      (interval_step (a := 21599) (b := 22367) (c := 23135) (by decide) (by decide) fastDenominator
      (interval_step (a := 21599) (b := 21983) (c := 22367) (by decide) (by decide) fastDenominator
      (interval_step (a := 21599) (b := 21727) (c := 21983) (by decide) (by decide) fastDenominator
      blockDen21599 (interval_step (a := 21727) (b := 21855) (c := 21983) (by decide) (by decide) fastDenominator
      blockDen21727 blockDen21855)) (interval_step (a := 21983) (b := 22111) (c := 22367) (by decide) (by decide) fastDenominator
      blockDen21983 (interval_step (a := 22111) (b := 22239) (c := 22367) (by decide) (by decide) fastDenominator
      blockDen22111 blockDen22239))) (interval_step (a := 22367) (b := 22751) (c := 23135) (by decide) (by decide) fastDenominator
      (interval_step (a := 22367) (b := 22495) (c := 22751) (by decide) (by decide) fastDenominator
      blockDen22367 (interval_step (a := 22495) (b := 22623) (c := 22751) (by decide) (by decide) fastDenominator
      blockDen22495 blockDen22623)) (interval_step (a := 22751) (b := 22879) (c := 23135) (by decide) (by decide) fastDenominator
      blockDen22751 (interval_step (a := 22879) (b := 23007) (c := 23135) (by decide) (by decide) fastDenominator
      blockDen22879 blockDen23007)))) (interval_step (a := 23135) (b := 23903) (c := 24799) (by decide) (by decide) fastDenominator
      (interval_step (a := 23135) (b := 23519) (c := 23903) (by decide) (by decide) fastDenominator
      (interval_step (a := 23135) (b := 23263) (c := 23519) (by decide) (by decide) fastDenominator
      blockDen23135 (interval_step (a := 23263) (b := 23391) (c := 23519) (by decide) (by decide) fastDenominator
      blockDen23263 blockDen23391)) (interval_step (a := 23519) (b := 23647) (c := 23903) (by decide) (by decide) fastDenominator
      blockDen23519 (interval_step (a := 23647) (b := 23775) (c := 23903) (by decide) (by decide) fastDenominator
      blockDen23647 blockDen23775))) (interval_step (a := 23903) (b := 24287) (c := 24799) (by decide) (by decide) fastDenominator
      (interval_step (a := 23903) (b := 24031) (c := 24287) (by decide) (by decide) fastDenominator
      blockDen23903 (interval_step (a := 24031) (b := 24159) (c := 24287) (by decide) (by decide) fastDenominator
      blockDen24031 blockDen24159)) (interval_step (a := 24287) (b := 24543) (c := 24799) (by decide) (by decide) fastDenominator
      (interval_step (a := 24287) (b := 24415) (c := 24543) (by decide) (by decide) fastDenominator
      blockDen24287 blockDen24415) (interval_step (a := 24543) (b := 24671) (c := 24799) (by decide) (by decide) fastDenominator
      blockDen24543 blockDen24671)))))))) (interval_step (a := 24799) (b := 37215) (c := 49254) (by decide) (by decide) fastDenominator
      (interval_step (a := 24799) (b := 30943) (c := 37215) (by decide) (by decide) fastDenominator
      (interval_step (a := 24799) (b := 27871) (c := 30943) (by decide) (by decide) fastDenominator
      (interval_step (a := 24799) (b := 26335) (c := 27871) (by decide) (by decide) fastDenominator
      (interval_step (a := 24799) (b := 25567) (c := 26335) (by decide) (by decide) fastDenominator
      (interval_step (a := 24799) (b := 25183) (c := 25567) (by decide) (by decide) fastDenominator
      (interval_step (a := 24799) (b := 24927) (c := 25183) (by decide) (by decide) fastDenominator
      blockDen24799 (interval_step (a := 24927) (b := 25055) (c := 25183) (by decide) (by decide) fastDenominator
      blockDen24927 blockDen25055)) (interval_step (a := 25183) (b := 25311) (c := 25567) (by decide) (by decide) fastDenominator
      blockDen25183 (interval_step (a := 25311) (b := 25439) (c := 25567) (by decide) (by decide) fastDenominator
      blockDen25311 blockDen25439))) (interval_step (a := 25567) (b := 25951) (c := 26335) (by decide) (by decide) fastDenominator
      (interval_step (a := 25567) (b := 25695) (c := 25951) (by decide) (by decide) fastDenominator
      blockDen25567 (interval_step (a := 25695) (b := 25823) (c := 25951) (by decide) (by decide) fastDenominator
      blockDen25695 blockDen25823)) (interval_step (a := 25951) (b := 26079) (c := 26335) (by decide) (by decide) fastDenominator
      blockDen25951 (interval_step (a := 26079) (b := 26207) (c := 26335) (by decide) (by decide) fastDenominator
      blockDen26079 blockDen26207)))) (interval_step (a := 26335) (b := 27103) (c := 27871) (by decide) (by decide) fastDenominator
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
      blockDen27615 blockDen27743))))) (interval_step (a := 27871) (b := 29407) (c := 30943) (by decide) (by decide) fastDenominator
      (interval_step (a := 27871) (b := 28639) (c := 29407) (by decide) (by decide) fastDenominator
      (interval_step (a := 27871) (b := 28255) (c := 28639) (by decide) (by decide) fastDenominator
      (interval_step (a := 27871) (b := 27999) (c := 28255) (by decide) (by decide) fastDenominator
      blockDen27871 (interval_step (a := 27999) (b := 28127) (c := 28255) (by decide) (by decide) fastDenominator
      blockDen27999 blockDen28127)) (interval_step (a := 28255) (b := 28383) (c := 28639) (by decide) (by decide) fastDenominator
      blockDen28255 (interval_step (a := 28383) (b := 28511) (c := 28639) (by decide) (by decide) fastDenominator
      blockDen28383 blockDen28511))) (interval_step (a := 28639) (b := 29023) (c := 29407) (by decide) (by decide) fastDenominator
      (interval_step (a := 28639) (b := 28767) (c := 29023) (by decide) (by decide) fastDenominator
      blockDen28639 (interval_step (a := 28767) (b := 28895) (c := 29023) (by decide) (by decide) fastDenominator
      blockDen28767 blockDen28895)) (interval_step (a := 29023) (b := 29151) (c := 29407) (by decide) (by decide) fastDenominator
      blockDen29023 (interval_step (a := 29151) (b := 29279) (c := 29407) (by decide) (by decide) fastDenominator
      blockDen29151 blockDen29279)))) (interval_step (a := 29407) (b := 30175) (c := 30943) (by decide) (by decide) fastDenominator
      (interval_step (a := 29407) (b := 29791) (c := 30175) (by decide) (by decide) fastDenominator
      (interval_step (a := 29407) (b := 29535) (c := 29791) (by decide) (by decide) fastDenominator
      blockDen29407 (interval_step (a := 29535) (b := 29663) (c := 29791) (by decide) (by decide) fastDenominator
      blockDen29535 blockDen29663)) (interval_step (a := 29791) (b := 29919) (c := 30175) (by decide) (by decide) fastDenominator
      blockDen29791 (interval_step (a := 29919) (b := 30047) (c := 30175) (by decide) (by decide) fastDenominator
      blockDen29919 blockDen30047))) (interval_step (a := 30175) (b := 30559) (c := 30943) (by decide) (by decide) fastDenominator
      (interval_step (a := 30175) (b := 30303) (c := 30559) (by decide) (by decide) fastDenominator
      blockDen30175 (interval_step (a := 30303) (b := 30431) (c := 30559) (by decide) (by decide) fastDenominator
      blockDen30303 blockDen30431)) (interval_step (a := 30559) (b := 30687) (c := 30943) (by decide) (by decide) fastDenominator
      blockDen30559 (interval_step (a := 30687) (b := 30815) (c := 30943) (by decide) (by decide) fastDenominator
      blockDen30687 blockDen30815)))))) (interval_step (a := 30943) (b := 34015) (c := 37215) (by decide) (by decide) fastDenominator
      (interval_step (a := 30943) (b := 32479) (c := 34015) (by decide) (by decide) fastDenominator
      (interval_step (a := 30943) (b := 31711) (c := 32479) (by decide) (by decide) fastDenominator
      (interval_step (a := 30943) (b := 31327) (c := 31711) (by decide) (by decide) fastDenominator
      (interval_step (a := 30943) (b := 31071) (c := 31327) (by decide) (by decide) fastDenominator
      blockDen30943 (interval_step (a := 31071) (b := 31199) (c := 31327) (by decide) (by decide) fastDenominator
      blockDen31071 blockDen31199)) (interval_step (a := 31327) (b := 31455) (c := 31711) (by decide) (by decide) fastDenominator
      blockDen31327 (interval_step (a := 31455) (b := 31583) (c := 31711) (by decide) (by decide) fastDenominator
      blockDen31455 blockDen31583))) (interval_step (a := 31711) (b := 32095) (c := 32479) (by decide) (by decide) fastDenominator
      (interval_step (a := 31711) (b := 31839) (c := 32095) (by decide) (by decide) fastDenominator
      blockDen31711 (interval_step (a := 31839) (b := 31967) (c := 32095) (by decide) (by decide) fastDenominator
      blockDen31839 blockDen31967)) (interval_step (a := 32095) (b := 32223) (c := 32479) (by decide) (by decide) fastDenominator
      blockDen32095 (interval_step (a := 32223) (b := 32351) (c := 32479) (by decide) (by decide) fastDenominator
      blockDen32223 blockDen32351)))) (interval_step (a := 32479) (b := 33247) (c := 34015) (by decide) (by decide) fastDenominator
      (interval_step (a := 32479) (b := 32863) (c := 33247) (by decide) (by decide) fastDenominator
      (interval_step (a := 32479) (b := 32607) (c := 32863) (by decide) (by decide) fastDenominator
      blockDen32479 (interval_step (a := 32607) (b := 32735) (c := 32863) (by decide) (by decide) fastDenominator
      blockDen32607 blockDen32735)) (interval_step (a := 32863) (b := 32991) (c := 33247) (by decide) (by decide) fastDenominator
      blockDen32863 (interval_step (a := 32991) (b := 33119) (c := 33247) (by decide) (by decide) fastDenominator
      blockDen32991 blockDen33119))) (interval_step (a := 33247) (b := 33631) (c := 34015) (by decide) (by decide) fastDenominator
      (interval_step (a := 33247) (b := 33375) (c := 33631) (by decide) (by decide) fastDenominator
      blockDen33247 (interval_step (a := 33375) (b := 33503) (c := 33631) (by decide) (by decide) fastDenominator
      blockDen33375 blockDen33503)) (interval_step (a := 33631) (b := 33759) (c := 34015) (by decide) (by decide) fastDenominator
      blockDen33631 (interval_step (a := 33759) (b := 33887) (c := 34015) (by decide) (by decide) fastDenominator
      blockDen33759 blockDen33887))))) (interval_step (a := 34015) (b := 35551) (c := 37215) (by decide) (by decide) fastDenominator
      (interval_step (a := 34015) (b := 34783) (c := 35551) (by decide) (by decide) fastDenominator
      (interval_step (a := 34015) (b := 34399) (c := 34783) (by decide) (by decide) fastDenominator
      (interval_step (a := 34015) (b := 34143) (c := 34399) (by decide) (by decide) fastDenominator
      blockDen34015 (interval_step (a := 34143) (b := 34271) (c := 34399) (by decide) (by decide) fastDenominator
      blockDen34143 blockDen34271)) (interval_step (a := 34399) (b := 34527) (c := 34783) (by decide) (by decide) fastDenominator
      blockDen34399 (interval_step (a := 34527) (b := 34655) (c := 34783) (by decide) (by decide) fastDenominator
      blockDen34527 blockDen34655))) (interval_step (a := 34783) (b := 35167) (c := 35551) (by decide) (by decide) fastDenominator
      (interval_step (a := 34783) (b := 34911) (c := 35167) (by decide) (by decide) fastDenominator
      blockDen34783 (interval_step (a := 34911) (b := 35039) (c := 35167) (by decide) (by decide) fastDenominator
      blockDen34911 blockDen35039)) (interval_step (a := 35167) (b := 35295) (c := 35551) (by decide) (by decide) fastDenominator
      blockDen35167 (interval_step (a := 35295) (b := 35423) (c := 35551) (by decide) (by decide) fastDenominator
      blockDen35295 blockDen35423)))) (interval_step (a := 35551) (b := 36319) (c := 37215) (by decide) (by decide) fastDenominator
      (interval_step (a := 35551) (b := 35935) (c := 36319) (by decide) (by decide) fastDenominator
      (interval_step (a := 35551) (b := 35679) (c := 35935) (by decide) (by decide) fastDenominator
      blockDen35551 (interval_step (a := 35679) (b := 35807) (c := 35935) (by decide) (by decide) fastDenominator
      blockDen35679 blockDen35807)) (interval_step (a := 35935) (b := 36063) (c := 36319) (by decide) (by decide) fastDenominator
      blockDen35935 (interval_step (a := 36063) (b := 36191) (c := 36319) (by decide) (by decide) fastDenominator
      blockDen36063 blockDen36191))) (interval_step (a := 36319) (b := 36703) (c := 37215) (by decide) (by decide) fastDenominator
      (interval_step (a := 36319) (b := 36447) (c := 36703) (by decide) (by decide) fastDenominator
      blockDen36319 (interval_step (a := 36447) (b := 36575) (c := 36703) (by decide) (by decide) fastDenominator
      blockDen36447 blockDen36575)) (interval_step (a := 36703) (b := 36959) (c := 37215) (by decide) (by decide) fastDenominator
      (interval_step (a := 36703) (b := 36831) (c := 36959) (by decide) (by decide) fastDenominator
      blockDen36703 blockDen36831) (interval_step (a := 36959) (b := 37087) (c := 37215) (by decide) (by decide) fastDenominator
      blockDen36959 blockDen37087))))))) (interval_step (a := 37215) (b := 43359) (c := 49254) (by decide) (by decide) fastDenominator
      (interval_step (a := 37215) (b := 40287) (c := 43359) (by decide) (by decide) fastDenominator
      (interval_step (a := 37215) (b := 38751) (c := 40287) (by decide) (by decide) fastDenominator
      (interval_step (a := 37215) (b := 37983) (c := 38751) (by decide) (by decide) fastDenominator
      (interval_step (a := 37215) (b := 37599) (c := 37983) (by decide) (by decide) fastDenominator
      (interval_step (a := 37215) (b := 37343) (c := 37599) (by decide) (by decide) fastDenominator
      blockDen37215 (interval_step (a := 37343) (b := 37471) (c := 37599) (by decide) (by decide) fastDenominator
      blockDen37343 blockDen37471)) (interval_step (a := 37599) (b := 37727) (c := 37983) (by decide) (by decide) fastDenominator
      blockDen37599 (interval_step (a := 37727) (b := 37855) (c := 37983) (by decide) (by decide) fastDenominator
      blockDen37727 blockDen37855))) (interval_step (a := 37983) (b := 38367) (c := 38751) (by decide) (by decide) fastDenominator
      (interval_step (a := 37983) (b := 38111) (c := 38367) (by decide) (by decide) fastDenominator
      blockDen37983 (interval_step (a := 38111) (b := 38239) (c := 38367) (by decide) (by decide) fastDenominator
      blockDen38111 blockDen38239)) (interval_step (a := 38367) (b := 38495) (c := 38751) (by decide) (by decide) fastDenominator
      blockDen38367 (interval_step (a := 38495) (b := 38623) (c := 38751) (by decide) (by decide) fastDenominator
      blockDen38495 blockDen38623)))) (interval_step (a := 38751) (b := 39519) (c := 40287) (by decide) (by decide) fastDenominator
      (interval_step (a := 38751) (b := 39135) (c := 39519) (by decide) (by decide) fastDenominator
      (interval_step (a := 38751) (b := 38879) (c := 39135) (by decide) (by decide) fastDenominator
      blockDen38751 (interval_step (a := 38879) (b := 39007) (c := 39135) (by decide) (by decide) fastDenominator
      blockDen38879 blockDen39007)) (interval_step (a := 39135) (b := 39263) (c := 39519) (by decide) (by decide) fastDenominator
      blockDen39135 (interval_step (a := 39263) (b := 39391) (c := 39519) (by decide) (by decide) fastDenominator
      blockDen39263 blockDen39391))) (interval_step (a := 39519) (b := 39903) (c := 40287) (by decide) (by decide) fastDenominator
      (interval_step (a := 39519) (b := 39647) (c := 39903) (by decide) (by decide) fastDenominator
      blockDen39519 (interval_step (a := 39647) (b := 39775) (c := 39903) (by decide) (by decide) fastDenominator
      blockDen39647 blockDen39775)) (interval_step (a := 39903) (b := 40031) (c := 40287) (by decide) (by decide) fastDenominator
      blockDen39903 (interval_step (a := 40031) (b := 40159) (c := 40287) (by decide) (by decide) fastDenominator
      blockDen40031 blockDen40159))))) (interval_step (a := 40287) (b := 41823) (c := 43359) (by decide) (by decide) fastDenominator
      (interval_step (a := 40287) (b := 41055) (c := 41823) (by decide) (by decide) fastDenominator
      (interval_step (a := 40287) (b := 40671) (c := 41055) (by decide) (by decide) fastDenominator
      (interval_step (a := 40287) (b := 40415) (c := 40671) (by decide) (by decide) fastDenominator
      blockDen40287 (interval_step (a := 40415) (b := 40543) (c := 40671) (by decide) (by decide) fastDenominator
      blockDen40415 blockDen40543)) (interval_step (a := 40671) (b := 40799) (c := 41055) (by decide) (by decide) fastDenominator
      blockDen40671 (interval_step (a := 40799) (b := 40927) (c := 41055) (by decide) (by decide) fastDenominator
      blockDen40799 blockDen40927))) (interval_step (a := 41055) (b := 41439) (c := 41823) (by decide) (by decide) fastDenominator
      (interval_step (a := 41055) (b := 41183) (c := 41439) (by decide) (by decide) fastDenominator
      blockDen41055 (interval_step (a := 41183) (b := 41311) (c := 41439) (by decide) (by decide) fastDenominator
      blockDen41183 blockDen41311)) (interval_step (a := 41439) (b := 41567) (c := 41823) (by decide) (by decide) fastDenominator
      blockDen41439 (interval_step (a := 41567) (b := 41695) (c := 41823) (by decide) (by decide) fastDenominator
      blockDen41567 blockDen41695)))) (interval_step (a := 41823) (b := 42591) (c := 43359) (by decide) (by decide) fastDenominator
      (interval_step (a := 41823) (b := 42207) (c := 42591) (by decide) (by decide) fastDenominator
      (interval_step (a := 41823) (b := 41951) (c := 42207) (by decide) (by decide) fastDenominator
      blockDen41823 (interval_step (a := 41951) (b := 42079) (c := 42207) (by decide) (by decide) fastDenominator
      blockDen41951 blockDen42079)) (interval_step (a := 42207) (b := 42335) (c := 42591) (by decide) (by decide) fastDenominator
      blockDen42207 (interval_step (a := 42335) (b := 42463) (c := 42591) (by decide) (by decide) fastDenominator
      blockDen42335 blockDen42463))) (interval_step (a := 42591) (b := 42975) (c := 43359) (by decide) (by decide) fastDenominator
      (interval_step (a := 42591) (b := 42719) (c := 42975) (by decide) (by decide) fastDenominator
      blockDen42591 (interval_step (a := 42719) (b := 42847) (c := 42975) (by decide) (by decide) fastDenominator
      blockDen42719 blockDen42847)) (interval_step (a := 42975) (b := 43103) (c := 43359) (by decide) (by decide) fastDenominator
      blockDen42975 (interval_step (a := 43103) (b := 43231) (c := 43359) (by decide) (by decide) fastDenominator
      blockDen43103 blockDen43231)))))) (interval_step (a := 43359) (b := 46431) (c := 49254) (by decide) (by decide) fastDenominator
      (interval_step (a := 43359) (b := 44895) (c := 46431) (by decide) (by decide) fastDenominator
      (interval_step (a := 43359) (b := 44127) (c := 44895) (by decide) (by decide) fastDenominator
      (interval_step (a := 43359) (b := 43743) (c := 44127) (by decide) (by decide) fastDenominator
      (interval_step (a := 43359) (b := 43487) (c := 43743) (by decide) (by decide) fastDenominator
      blockDen43359 (interval_step (a := 43487) (b := 43615) (c := 43743) (by decide) (by decide) fastDenominator
      blockDen43487 blockDen43615)) (interval_step (a := 43743) (b := 43871) (c := 44127) (by decide) (by decide) fastDenominator
      blockDen43743 (interval_step (a := 43871) (b := 43999) (c := 44127) (by decide) (by decide) fastDenominator
      blockDen43871 blockDen43999))) (interval_step (a := 44127) (b := 44511) (c := 44895) (by decide) (by decide) fastDenominator
      (interval_step (a := 44127) (b := 44255) (c := 44511) (by decide) (by decide) fastDenominator
      blockDen44127 (interval_step (a := 44255) (b := 44383) (c := 44511) (by decide) (by decide) fastDenominator
      blockDen44255 blockDen44383)) (interval_step (a := 44511) (b := 44639) (c := 44895) (by decide) (by decide) fastDenominator
      blockDen44511 (interval_step (a := 44639) (b := 44767) (c := 44895) (by decide) (by decide) fastDenominator
      blockDen44639 blockDen44767)))) (interval_step (a := 44895) (b := 45663) (c := 46431) (by decide) (by decide) fastDenominator
      (interval_step (a := 44895) (b := 45279) (c := 45663) (by decide) (by decide) fastDenominator
      (interval_step (a := 44895) (b := 45023) (c := 45279) (by decide) (by decide) fastDenominator
      blockDen44895 (interval_step (a := 45023) (b := 45151) (c := 45279) (by decide) (by decide) fastDenominator
      blockDen45023 blockDen45151)) (interval_step (a := 45279) (b := 45407) (c := 45663) (by decide) (by decide) fastDenominator
      blockDen45279 (interval_step (a := 45407) (b := 45535) (c := 45663) (by decide) (by decide) fastDenominator
      blockDen45407 blockDen45535))) (interval_step (a := 45663) (b := 46047) (c := 46431) (by decide) (by decide) fastDenominator
      (interval_step (a := 45663) (b := 45791) (c := 46047) (by decide) (by decide) fastDenominator
      blockDen45663 (interval_step (a := 45791) (b := 45919) (c := 46047) (by decide) (by decide) fastDenominator
      blockDen45791 blockDen45919)) (interval_step (a := 46047) (b := 46175) (c := 46431) (by decide) (by decide) fastDenominator
      blockDen46047 (interval_step (a := 46175) (b := 46303) (c := 46431) (by decide) (by decide) fastDenominator
      blockDen46175 blockDen46303))))) (interval_step (a := 46431) (b := 47796) (c := 49254) (by decide) (by decide) fastDenominator
      (interval_step (a := 46431) (b := 47028) (c := 47796) (by decide) (by decide) fastDenominator
      (interval_step (a := 46431) (b := 46644) (c := 47028) (by decide) (by decide) fastDenominator
      (interval_step (a := 46431) (b := 46559) (c := 46644) (by decide) (by decide) fastDenominator
      blockDen46431 (interval_step (a := 46559) (b := 46643) (c := 46644) (by decide) (by decide) fastDenominator
      blockDen46559 blockDen46643)) (interval_step (a := 46644) (b := 46772) (c := 47028) (by decide) (by decide) fastDenominator
      blockDen46644 (interval_step (a := 46772) (b := 46900) (c := 47028) (by decide) (by decide) fastDenominator
      blockDen46772 blockDen46900))) (interval_step (a := 47028) (b := 47412) (c := 47796) (by decide) (by decide) fastDenominator
      (interval_step (a := 47028) (b := 47156) (c := 47412) (by decide) (by decide) fastDenominator
      blockDen47028 (interval_step (a := 47156) (b := 47284) (c := 47412) (by decide) (by decide) fastDenominator
      blockDen47156 blockDen47284)) (interval_step (a := 47412) (b := 47540) (c := 47796) (by decide) (by decide) fastDenominator
      blockDen47412 (interval_step (a := 47540) (b := 47668) (c := 47796) (by decide) (by decide) fastDenominator
      blockDen47540 blockDen47668)))) (interval_step (a := 47796) (b := 48564) (c := 49254) (by decide) (by decide) fastDenominator
      (interval_step (a := 47796) (b := 48180) (c := 48564) (by decide) (by decide) fastDenominator
      (interval_step (a := 47796) (b := 47924) (c := 48180) (by decide) (by decide) fastDenominator
      blockDen47796 (interval_step (a := 47924) (b := 48052) (c := 48180) (by decide) (by decide) fastDenominator
      blockDen47924 blockDen48052)) (interval_step (a := 48180) (b := 48308) (c := 48564) (by decide) (by decide) fastDenominator
      blockDen48180 (interval_step (a := 48308) (b := 48436) (c := 48564) (by decide) (by decide) fastDenominator
      blockDen48308 blockDen48436))) (interval_step (a := 48564) (b := 48948) (c := 49254) (by decide) (by decide) fastDenominator
      (interval_step (a := 48564) (b := 48692) (c := 48948) (by decide) (by decide) fastDenominator
      blockDen48564 (interval_step (a := 48692) (b := 48820) (c := 48948) (by decide) (by decide) fastDenominator
      blockDen48692 blockDen48820)) (interval_step (a := 48948) (b := 49204) (c := 49254) (by decide) (by decide) fastDenominator
      (interval_step (a := 48948) (b := 49076) (c := 49204) (by decide) (by decide) fastDenominator
      blockDen48948 blockDen49076) (interval_step (a := 49204) (b := 49253) (c := 49254) (by decide) (by decide) fastDenominator
      blockDen49204 blockDen49253)))))))))]
  decide +kernel

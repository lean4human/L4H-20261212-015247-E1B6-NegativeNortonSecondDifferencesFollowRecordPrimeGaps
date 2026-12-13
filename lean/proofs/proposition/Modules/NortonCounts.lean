import NortonBlocks0
import NortonBlocks1
import NortonBlocks2
import NortonBlocks3
import NortonBlocks4
import NortonBlocks5
import NortonBlocks6
import NortonBlocks7
import NortonBlocks8
import NortonBlocks9
import NortonBlocks10
import NortonBlocks11
import NortonBlocks12
import NortonBlocks13
import NortonBlocks14
import NortonBlocks15
import NortonBlocks16
import NortonBlocks17

open scoped BigOperators

private theorem count_step (a w b c d : ℕ) (hb : a + w = b)
    (hl : Nat.count (fun p => fastPrime p = true) a = c)
    (hr : Nat.count (fun p => fastPrime (a + p) = true) w = d) :
    Nat.count (fun p => fastPrime p = true) b = c + d := by
  rw [← hb, Nat.count_add, hl, hr]

private theorem count0 : Nat.count (fun p => fastPrime p = true) 0 = 0 := Nat.count_zero _

private theorem count113 : Nat.count (fun p => fastPrime p = true) 113 = 29 := by
  exact count_step 0 113 113 0 29 (by decide) count0 blockCount0

private theorem count127 : Nat.count (fun p => fastPrime p = true) 127 = 30 := by
  exact count_step 113 14 127 29 1 (by decide) count113 blockCount113

private theorem count199 : Nat.count (fun p => fastPrime p = true) 199 = 45 := by
  exact count_step 127 72 199 30 15 (by decide) count127 blockCount127

private theorem count211 : Nat.count (fun p => fastPrime p = true) 211 = 46 := by
  exact count_step 199 12 211 45 1 (by decide) count199 blockCount199

private theorem count223 : Nat.count (fun p => fastPrime p = true) 223 = 47 := by
  exact count_step 211 12 223 46 1 (by decide) count211 blockCount211

private theorem count351 : Nat.count (fun p => fastPrime p = true) 351 = 70 := by
  exact count_step 223 128 351 47 23 (by decide) count223 blockCount223

private theorem count479 : Nat.count (fun p => fastPrime p = true) 479 = 91 := by
  exact count_step 351 128 479 70 21 (by decide) count351 blockCount351

private theorem count607 : Nat.count (fun p => fastPrime p = true) 607 = 110 := by
  exact count_step 479 128 607 91 19 (by decide) count479 blockCount479

private theorem count735 : Nat.count (fun p => fastPrime p = true) 735 = 130 := by
  exact count_step 607 128 735 110 20 (by decide) count607 blockCount607

private theorem count863 : Nat.count (fun p => fastPrime p = true) 863 = 149 := by
  exact count_step 735 128 863 130 19 (by decide) count735 blockCount735

private theorem count991 : Nat.count (fun p => fastPrime p = true) 991 = 166 := by
  exact count_step 863 128 991 149 17 (by decide) count863 blockCount863

private theorem count1119 : Nat.count (fun p => fastPrime p = true) 1119 = 187 := by
  exact count_step 991 128 1119 166 21 (by decide) count991 blockCount991

private theorem count1247 : Nat.count (fun p => fastPrime p = true) 1247 = 203 := by
  exact count_step 1119 128 1247 187 16 (by decide) count1119 blockCount1119

private theorem count1375 : Nat.count (fun p => fastPrime p = true) 1375 = 220 := by
  exact count_step 1247 128 1375 203 17 (by decide) count1247 blockCount1247

private theorem count1503 : Nat.count (fun p => fastPrime p = true) 1503 = 239 := by
  exact count_step 1375 128 1503 220 19 (by decide) count1375 blockCount1375

private theorem count1631 : Nat.count (fun p => fastPrime p = true) 1631 = 258 := by
  exact count_step 1503 128 1631 239 19 (by decide) count1503 blockCount1503

private theorem count1759 : Nat.count (fun p => fastPrime p = true) 1759 = 273 := by
  exact count_step 1631 128 1759 258 15 (by decide) count1631 blockCount1631

private theorem count1887 : Nat.count (fun p => fastPrime p = true) 1887 = 289 := by
  exact count_step 1759 128 1887 273 16 (by decide) count1759 blockCount1759

private theorem count2015 : Nat.count (fun p => fastPrime p = true) 2015 = 305 := by
  exact count_step 1887 128 2015 289 16 (by decide) count1887 blockCount1887

private theorem count2143 : Nat.count (fun p => fastPrime p = true) 2143 = 323 := by
  exact count_step 2015 128 2143 305 18 (by decide) count2015 blockCount2015

private theorem count2271 : Nat.count (fun p => fastPrime p = true) 2271 = 337 := by
  exact count_step 2143 128 2271 323 14 (by decide) count2143 blockCount2143

private theorem count2399 : Nat.count (fun p => fastPrime p = true) 2399 = 356 := by
  exact count_step 2271 128 2399 337 19 (by decide) count2271 blockCount2271

private theorem count2527 : Nat.count (fun p => fastPrime p = true) 2527 = 369 := by
  exact count_step 2399 128 2527 356 13 (by decide) count2399 blockCount2399

private theorem count2655 : Nat.count (fun p => fastPrime p = true) 2655 = 383 := by
  exact count_step 2527 128 2655 369 14 (by decide) count2527 blockCount2527

private theorem count2783 : Nat.count (fun p => fastPrime p = true) 2783 = 404 := by
  exact count_step 2655 128 2783 383 21 (by decide) count2655 blockCount2655

private theorem count2911 : Nat.count (fun p => fastPrime p = true) 2911 = 421 := by
  exact count_step 2783 128 2911 404 17 (by decide) count2783 blockCount2783

private theorem count3039 : Nat.count (fun p => fastPrime p = true) 3039 = 435 := by
  exact count_step 2911 128 3039 421 14 (by decide) count2911 blockCount2911

private theorem count3167 : Nat.count (fun p => fastPrime p = true) 3167 = 447 := by
  exact count_step 3039 128 3167 435 12 (by decide) count3039 blockCount3039

private theorem count3295 : Nat.count (fun p => fastPrime p = true) 3295 = 462 := by
  exact count_step 3167 128 3295 447 15 (by decide) count3167 blockCount3167

private theorem count3423 : Nat.count (fun p => fastPrime p = true) 3423 = 480 := by
  exact count_step 3295 128 3423 462 18 (by decide) count3295 blockCount3295

private theorem count3551 : Nat.count (fun p => fastPrime p = true) 3551 = 497 := by
  exact count_step 3423 128 3551 480 17 (by decide) count3423 blockCount3423

private theorem count3679 : Nat.count (fun p => fastPrime p = true) 3679 = 514 := by
  exact count_step 3551 128 3679 497 17 (by decide) count3551 blockCount3551

private theorem count3807 : Nat.count (fun p => fastPrime p = true) 3807 = 529 := by
  exact count_step 3679 128 3807 514 15 (by decide) count3679 blockCount3679

private theorem count3935 : Nat.count (fun p => fastPrime p = true) 3935 = 546 := by
  exact count_step 3807 128 3935 529 17 (by decide) count3807 blockCount3807

private theorem count4063 : Nat.count (fun p => fastPrime p = true) 4063 = 560 := by
  exact count_step 3935 128 4063 546 14 (by decide) count3935 blockCount3935

private theorem count4191 : Nat.count (fun p => fastPrime p = true) 4191 = 574 := by
  exact count_step 4063 128 4191 560 14 (by decide) count4063 blockCount4063

private theorem count4319 : Nat.count (fun p => fastPrime p = true) 4319 = 590 := by
  exact count_step 4191 128 4319 574 16 (by decide) count4191 blockCount4191

private theorem count4447 : Nat.count (fun p => fastPrime p = true) 4447 = 603 := by
  exact count_step 4319 128 4447 590 13 (by decide) count4319 blockCount4319

private theorem count4575 : Nat.count (fun p => fastPrime p = true) 4575 = 619 := by
  exact count_step 4447 128 4575 603 16 (by decide) count4447 blockCount4447

private theorem count4703 : Nat.count (fun p => fastPrime p = true) 4703 = 634 := by
  exact count_step 4575 128 4703 619 15 (by decide) count4575 blockCount4575

private theorem count4831 : Nat.count (fun p => fastPrime p = true) 4831 = 649 := by
  exact count_step 4703 128 4831 634 15 (by decide) count4703 blockCount4703

private theorem count4959 : Nat.count (fun p => fastPrime p = true) 4959 = 663 := by
  exact count_step 4831 128 4959 649 14 (by decide) count4831 blockCount4831

private theorem count5087 : Nat.count (fun p => fastPrime p = true) 5087 = 679 := by
  exact count_step 4959 128 5087 663 16 (by decide) count4959 blockCount4959

private theorem count5215 : Nat.count (fun p => fastPrime p = true) 5215 = 693 := by
  exact count_step 5087 128 5215 679 14 (by decide) count5087 blockCount5087

private theorem count5343 : Nat.count (fun p => fastPrime p = true) 5343 = 706 := by
  exact count_step 5215 128 5343 693 13 (by decide) count5215 blockCount5215

private theorem count5471 : Nat.count (fun p => fastPrime p = true) 5471 = 721 := by
  exact count_step 5343 128 5471 706 15 (by decide) count5343 blockCount5343

private theorem count5599 : Nat.count (fun p => fastPrime p = true) 5599 = 738 := by
  exact count_step 5471 128 5599 721 17 (by decide) count5471 blockCount5471

private theorem count5727 : Nat.count (fun p => fastPrime p = true) 5727 = 753 := by
  exact count_step 5599 128 5727 738 15 (by decide) count5599 blockCount5599

private theorem count5855 : Nat.count (fun p => fastPrime p = true) 5855 = 769 := by
  exact count_step 5727 128 5855 753 16 (by decide) count5727 blockCount5727

private theorem count5983 : Nat.count (fun p => fastPrime p = true) 5983 = 782 := by
  exact count_step 5855 128 5983 769 13 (by decide) count5855 blockCount5855

private theorem count6111 : Nat.count (fun p => fastPrime p = true) 6111 = 796 := by
  exact count_step 5983 128 6111 782 14 (by decide) count5983 blockCount5983

private theorem count6239 : Nat.count (fun p => fastPrime p = true) 6239 = 811 := by
  exact count_step 6111 128 6239 796 15 (by decide) count6111 blockCount6111

private theorem count6367 : Nat.count (fun p => fastPrime p = true) 6367 = 829 := by
  exact count_step 6239 128 6367 811 18 (by decide) count6239 blockCount6239

private theorem count6495 : Nat.count (fun p => fastPrime p = true) 6495 = 842 := by
  exact count_step 6367 128 6495 829 13 (by decide) count6367 blockCount6367

private theorem count6623 : Nat.count (fun p => fastPrime p = true) 6623 = 855 := by
  exact count_step 6495 128 6623 842 13 (by decide) count6495 blockCount6495

private theorem count6751 : Nat.count (fun p => fastPrime p = true) 6751 = 869 := by
  exact count_step 6623 128 6751 855 14 (by decide) count6623 blockCount6623

private theorem count6879 : Nat.count (fun p => fastPrime p = true) 6879 = 885 := by
  exact count_step 6751 128 6879 869 16 (by decide) count6751 blockCount6751

private theorem count7007 : Nat.count (fun p => fastPrime p = true) 7007 = 901 := by
  exact count_step 6879 128 7007 885 16 (by decide) count6879 blockCount6879

private theorem count7135 : Nat.count (fun p => fastPrime p = true) 7135 = 914 := by
  exact count_step 7007 128 7135 901 13 (by decide) count7007 blockCount7007

private theorem count7263 : Nat.count (fun p => fastPrime p = true) 7263 = 928 := by
  exact count_step 7135 128 7263 914 14 (by decide) count7135 blockCount7135

private theorem count7391 : Nat.count (fun p => fastPrime p = true) 7391 = 938 := by
  exact count_step 7263 128 7391 928 10 (by decide) count7263 blockCount7263

private theorem count7519 : Nat.count (fun p => fastPrime p = true) 7519 = 952 := by
  exact count_step 7391 128 7519 938 14 (by decide) count7391 blockCount7391

private theorem count7647 : Nat.count (fun p => fastPrime p = true) 7647 = 970 := by
  exact count_step 7519 128 7647 952 18 (by decide) count7519 blockCount7519

private theorem count7775 : Nat.count (fun p => fastPrime p = true) 7775 = 985 := by
  exact count_step 7647 128 7775 970 15 (by decide) count7647 blockCount7647

private theorem count7903 : Nat.count (fun p => fastPrime p = true) 7903 = 998 := by
  exact count_step 7775 128 7903 985 13 (by decide) count7775 blockCount7775

private theorem count8031 : Nat.count (fun p => fastPrime p = true) 8031 = 1010 := by
  exact count_step 7903 128 8031 998 12 (by decide) count7903 blockCount7903

private theorem count8159 : Nat.count (fun p => fastPrime p = true) 8159 = 1023 := by
  exact count_step 8031 128 8159 1010 13 (by decide) count8031 blockCount8031

private theorem count8287 : Nat.count (fun p => fastPrime p = true) 8287 = 1038 := by
  exact count_step 8159 128 8287 1023 15 (by decide) count8159 blockCount8159

private theorem count8415 : Nat.count (fun p => fastPrime p = true) 8415 = 1051 := by
  exact count_step 8287 128 8415 1038 13 (by decide) count8287 blockCount8287

private theorem count8543 : Nat.count (fun p => fastPrime p = true) 8543 = 1065 := by
  exact count_step 8415 128 8543 1051 14 (by decide) count8415 blockCount8415

private theorem count8671 : Nat.count (fun p => fastPrime p = true) 8671 = 1079 := by
  exact count_step 8543 128 8671 1065 14 (by decide) count8543 blockCount8543

private theorem count8799 : Nat.count (fun p => fastPrime p = true) 8799 = 1095 := by
  exact count_step 8671 128 8799 1079 16 (by decide) count8671 blockCount8671

private theorem count8927 : Nat.count (fun p => fastPrime p = true) 8927 = 1109 := by
  exact count_step 8799 128 8927 1095 14 (by decide) count8799 blockCount8799

private theorem count9055 : Nat.count (fun p => fastPrime p = true) 9055 = 1125 := by
  exact count_step 8927 128 9055 1109 16 (by decide) count8927 blockCount8927

private theorem count9183 : Nat.count (fun p => fastPrime p = true) 9183 = 1138 := by
  exact count_step 9055 128 9183 1125 13 (by decide) count9055 blockCount9055

private theorem count9311 : Nat.count (fun p => fastPrime p = true) 9311 = 1151 := by
  exact count_step 9183 128 9311 1138 13 (by decide) count9183 blockCount9183

private theorem count9439 : Nat.count (fun p => fastPrime p = true) 9439 = 1169 := by
  exact count_step 9311 128 9439 1151 18 (by decide) count9311 blockCount9311

private theorem count9567 : Nat.count (fun p => fastPrime p = true) 9567 = 1183 := by
  exact count_step 9439 128 9567 1169 14 (by decide) count9439 blockCount9439

private theorem count9695 : Nat.count (fun p => fastPrime p = true) 9695 = 1196 := by
  exact count_step 9567 128 9695 1183 13 (by decide) count9567 blockCount9567

private theorem count9823 : Nat.count (fun p => fastPrime p = true) 9823 = 1211 := by
  exact count_step 9695 128 9823 1196 15 (by decide) count9695 blockCount9695

private theorem count9951 : Nat.count (fun p => fastPrime p = true) 9951 = 1227 := by
  exact count_step 9823 128 9951 1211 16 (by decide) count9823 blockCount9823

private theorem count10079 : Nat.count (fun p => fastPrime p = true) 10079 = 1236 := by
  exact count_step 9951 128 10079 1227 9 (by decide) count9951 blockCount9951

private theorem count10207 : Nat.count (fun p => fastPrime p = true) 10207 = 1252 := by
  exact count_step 10079 128 10207 1236 16 (by decide) count10079 blockCount10079

private theorem count10335 : Nat.count (fun p => fastPrime p = true) 10335 = 1268 := by
  exact count_step 10207 128 10335 1252 16 (by decide) count10207 blockCount10207

private theorem count10463 : Nat.count (fun p => fastPrime p = true) 10463 = 1280 := by
  exact count_step 10335 128 10463 1268 12 (by decide) count10335 blockCount10335

private theorem count10591 : Nat.count (fun p => fastPrime p = true) 10591 = 1291 := by
  exact count_step 10463 128 10591 1280 11 (by decide) count10463 blockCount10463

private theorem count10719 : Nat.count (fun p => fastPrime p = true) 10719 = 1306 := by
  exact count_step 10591 128 10719 1291 15 (by decide) count10591 blockCount10591

private theorem count10847 : Nat.count (fun p => fastPrime p = true) 10847 = 1317 := by
  exact count_step 10719 128 10847 1306 11 (by decide) count10719 blockCount10719

private theorem count10975 : Nat.count (fun p => fastPrime p = true) 10975 = 1332 := by
  exact count_step 10847 128 10975 1317 15 (by decide) count10847 blockCount10847

private theorem count11103 : Nat.count (fun p => fastPrime p = true) 11103 = 1345 := by
  exact count_step 10975 128 11103 1332 13 (by decide) count10975 blockCount10975

private theorem count11231 : Nat.count (fun p => fastPrime p = true) 11231 = 1357 := by
  exact count_step 11103 128 11231 1345 12 (by decide) count11103 blockCount11103

private theorem count11359 : Nat.count (fun p => fastPrime p = true) 11359 = 1372 := by
  exact count_step 11231 128 11359 1357 15 (by decide) count11231 blockCount11231

private theorem count11487 : Nat.count (fun p => fastPrime p = true) 11487 = 1384 := by
  exact count_step 11359 128 11487 1372 12 (by decide) count11359 blockCount11359

private theorem count11615 : Nat.count (fun p => fastPrime p = true) 11615 = 1396 := by
  exact count_step 11487 128 11615 1384 12 (by decide) count11487 blockCount11487

private theorem count11743 : Nat.count (fun p => fastPrime p = true) 11743 = 1408 := by
  exact count_step 11615 128 11743 1396 12 (by decide) count11615 blockCount11615

private theorem count11871 : Nat.count (fun p => fastPrime p = true) 11871 = 1423 := by
  exact count_step 11743 128 11871 1408 15 (by decide) count11743 blockCount11743

private theorem count11999 : Nat.count (fun p => fastPrime p = true) 11999 = 1438 := by
  exact count_step 11871 128 11999 1423 15 (by decide) count11871 blockCount11871

private theorem count12127 : Nat.count (fun p => fastPrime p = true) 12127 = 1452 := by
  exact count_step 11999 128 12127 1438 14 (by decide) count11999 blockCount11999

private theorem count12255 : Nat.count (fun p => fastPrime p = true) 12255 = 1465 := by
  exact count_step 12127 128 12255 1452 13 (by decide) count12127 blockCount12127

private theorem count12383 : Nat.count (fun p => fastPrime p = true) 12383 = 1478 := by
  exact count_step 12255 128 12383 1465 13 (by decide) count12255 blockCount12255

private theorem count12511 : Nat.count (fun p => fastPrime p = true) 12511 = 1493 := by
  exact count_step 12383 128 12511 1478 15 (by decide) count12383 blockCount12383

private theorem count12639 : Nat.count (fun p => fastPrime p = true) 12639 = 1509 := by
  exact count_step 12511 128 12639 1493 16 (by decide) count12511 blockCount12511

private theorem count12767 : Nat.count (fun p => fastPrime p = true) 12767 = 1523 := by
  exact count_step 12639 128 12767 1509 14 (by decide) count12639 blockCount12639

private theorem count12895 : Nat.count (fun p => fastPrime p = true) 12895 = 1534 := by
  exact count_step 12767 128 12895 1523 11 (by decide) count12767 blockCount12767

private theorem count13023 : Nat.count (fun p => fastPrime p = true) 13023 = 1551 := by
  exact count_step 12895 128 13023 1534 17 (by decide) count12895 blockCount12895

private theorem count13151 : Nat.count (fun p => fastPrime p = true) 13151 = 1563 := by
  exact count_step 13023 128 13151 1551 12 (by decide) count13023 blockCount13023

private theorem count13279 : Nat.count (fun p => fastPrime p = true) 13279 = 1577 := by
  exact count_step 13151 128 13279 1563 14 (by decide) count13151 blockCount13151

private theorem count13407 : Nat.count (fun p => fastPrime p = true) 13407 = 1589 := by
  exact count_step 13279 128 13407 1577 12 (by decide) count13279 blockCount13279

private theorem count13535 : Nat.count (fun p => fastPrime p = true) 13535 = 1602 := by
  exact count_step 13407 128 13535 1589 13 (by decide) count13407 blockCount13407

private theorem count13663 : Nat.count (fun p => fastPrime p = true) 13663 = 1613 := by
  exact count_step 13535 128 13663 1602 11 (by decide) count13535 blockCount13535

private theorem count13791 : Nat.count (fun p => fastPrime p = true) 13791 = 1631 := by
  exact count_step 13663 128 13791 1613 18 (by decide) count13663 blockCount13663

private theorem count13919 : Nat.count (fun p => fastPrime p = true) 13919 = 1645 := by
  exact count_step 13791 128 13919 1631 14 (by decide) count13791 blockCount13791

private theorem count14047 : Nat.count (fun p => fastPrime p = true) 14047 = 1656 := by
  exact count_step 13919 128 14047 1645 11 (by decide) count13919 blockCount13919

private theorem count14175 : Nat.count (fun p => fastPrime p = true) 14175 = 1668 := by
  exact count_step 14047 128 14175 1656 12 (by decide) count14047 blockCount14047

private theorem count14303 : Nat.count (fun p => fastPrime p = true) 14303 = 1677 := by
  exact count_step 14175 128 14303 1668 9 (by decide) count14175 blockCount14175

private theorem count14431 : Nat.count (fun p => fastPrime p = true) 14431 = 1691 := by
  exact count_step 14303 128 14431 1677 14 (by decide) count14303 blockCount14303

private theorem count14559 : Nat.count (fun p => fastPrime p = true) 14559 = 1706 := by
  exact count_step 14431 128 14559 1691 15 (by decide) count14431 blockCount14431

private theorem count14687 : Nat.count (fun p => fastPrime p = true) 14687 = 1719 := by
  exact count_step 14559 128 14687 1706 13 (by decide) count14559 blockCount14559

private theorem count14815 : Nat.count (fun p => fastPrime p = true) 14815 = 1735 := by
  exact count_step 14687 128 14815 1719 16 (by decide) count14687 blockCount14687

private theorem count14943 : Nat.count (fun p => fastPrime p = true) 14943 = 1749 := by
  exact count_step 14815 128 14943 1735 14 (by decide) count14815 blockCount14815

private theorem count15071 : Nat.count (fun p => fastPrime p = true) 15071 = 1759 := by
  exact count_step 14943 128 15071 1749 10 (by decide) count14943 blockCount14943

private theorem count15199 : Nat.count (fun p => fastPrime p = true) 15199 = 1774 := by
  exact count_step 15071 128 15199 1759 15 (by decide) count15071 blockCount15071

private theorem count15327 : Nat.count (fun p => fastPrime p = true) 15327 = 1790 := by
  exact count_step 15199 128 15327 1774 16 (by decide) count15199 blockCount15199

private theorem count15455 : Nat.count (fun p => fastPrime p = true) 15455 = 1805 := by
  exact count_step 15327 128 15455 1790 15 (by decide) count15327 blockCount15327

private theorem count15583 : Nat.count (fun p => fastPrime p = true) 15583 = 1817 := by
  exact count_step 15455 128 15583 1805 12 (by decide) count15455 blockCount15455

private theorem count15711 : Nat.count (fun p => fastPrime p = true) 15711 = 1831 := by
  exact count_step 15583 128 15711 1817 14 (by decide) count15583 blockCount15583

private theorem count15839 : Nat.count (fun p => fastPrime p = true) 15839 = 1847 := by
  exact count_step 15711 128 15839 1831 16 (by decide) count15711 blockCount15711

private theorem count15967 : Nat.count (fun p => fastPrime p = true) 15967 = 1859 := by
  exact count_step 15839 128 15967 1847 12 (by decide) count15839 blockCount15839

private theorem count16095 : Nat.count (fun p => fastPrime p = true) 16095 = 1873 := by
  exact count_step 15967 128 16095 1859 14 (by decide) count15967 blockCount15967

private theorem count16223 : Nat.count (fun p => fastPrime p = true) 16223 = 1884 := by
  exact count_step 16095 128 16223 1873 11 (by decide) count16095 blockCount16095

private theorem count16351 : Nat.count (fun p => fastPrime p = true) 16351 = 1896 := by
  exact count_step 16223 128 16351 1884 12 (by decide) count16223 blockCount16223

private theorem count16479 : Nat.count (fun p => fastPrime p = true) 16479 = 1909 := by
  exact count_step 16351 128 16479 1896 13 (by decide) count16351 blockCount16351

private theorem count16607 : Nat.count (fun p => fastPrime p = true) 16607 = 1920 := by
  exact count_step 16479 128 16607 1909 11 (by decide) count16479 blockCount16479

private theorem count16735 : Nat.count (fun p => fastPrime p = true) 16735 = 1934 := by
  exact count_step 16607 128 16735 1920 14 (by decide) count16607 blockCount16607

private theorem count16863 : Nat.count (fun p => fastPrime p = true) 16863 = 1944 := by
  exact count_step 16735 128 16863 1934 10 (by decide) count16735 blockCount16735

private theorem count16991 : Nat.count (fun p => fastPrime p = true) 16991 = 1959 := by
  exact count_step 16863 128 16991 1944 15 (by decide) count16863 blockCount16863

private theorem count17119 : Nat.count (fun p => fastPrime p = true) 17119 = 1973 := by
  exact count_step 16991 128 17119 1959 14 (by decide) count16991 blockCount16991

private theorem count17247 : Nat.count (fun p => fastPrime p = true) 17247 = 1985 := by
  exact count_step 17119 128 17247 1973 12 (by decide) count17119 blockCount17119

private theorem count17375 : Nat.count (fun p => fastPrime p = true) 17375 = 1996 := by
  exact count_step 17247 128 17375 1985 11 (by decide) count17247 blockCount17247

private theorem count17503 : Nat.count (fun p => fastPrime p = true) 17503 = 2014 := by
  exact count_step 17375 128 17503 1996 18 (by decide) count17375 blockCount17375

private theorem count17631 : Nat.count (fun p => fastPrime p = true) 17631 = 2027 := by
  exact count_step 17503 128 17631 2014 13 (by decide) count17503 blockCount17503

private theorem count17759 : Nat.count (fun p => fastPrime p = true) 17759 = 2038 := by
  exact count_step 17631 128 17759 2027 11 (by decide) count17631 blockCount17631

private theorem count17887 : Nat.count (fun p => fastPrime p = true) 17887 = 2049 := by
  exact count_step 17759 128 17887 2038 11 (by decide) count17759 blockCount17759

private theorem count18015 : Nat.count (fun p => fastPrime p = true) 18015 = 2065 := by
  exact count_step 17887 128 18015 2049 16 (by decide) count17887 blockCount17887

private theorem count18143 : Nat.count (fun p => fastPrime p = true) 18143 = 2079 := by
  exact count_step 18015 128 18143 2065 14 (by decide) count18015 blockCount18015

private theorem count18271 : Nat.count (fun p => fastPrime p = true) 18271 = 2094 := by
  exact count_step 18143 128 18271 2079 15 (by decide) count18143 blockCount18143

private theorem count18399 : Nat.count (fun p => fastPrime p = true) 18399 = 2107 := by
  exact count_step 18271 128 18399 2094 13 (by decide) count18271 blockCount18271

private theorem count18527 : Nat.count (fun p => fastPrime p = true) 18527 = 2122 := by
  exact count_step 18399 128 18527 2107 15 (by decide) count18399 blockCount18399

private theorem count18655 : Nat.count (fun p => fastPrime p = true) 18655 = 2130 := by
  exact count_step 18527 128 18655 2122 8 (by decide) count18527 blockCount18527

private theorem count18783 : Nat.count (fun p => fastPrime p = true) 18783 = 2142 := by
  exact count_step 18655 128 18783 2130 12 (by decide) count18655 blockCount18655

private theorem count18911 : Nat.count (fun p => fastPrime p = true) 18911 = 2150 := by
  exact count_step 18783 128 18911 2142 8 (by decide) count18783 blockCount18783

private theorem count19039 : Nat.count (fun p => fastPrime p = true) 19039 = 2163 := by
  exact count_step 18911 128 19039 2150 13 (by decide) count18911 blockCount18911

private theorem count19167 : Nat.count (fun p => fastPrime p = true) 19167 = 2174 := by
  exact count_step 19039 128 19167 2163 11 (by decide) count19039 blockCount19039

private theorem count19295 : Nat.count (fun p => fastPrime p = true) 19295 = 2187 := by
  exact count_step 19167 128 19295 2174 13 (by decide) count19167 blockCount19167

private theorem count19423 : Nat.count (fun p => fastPrime p = true) 19423 = 2199 := by
  exact count_step 19295 128 19423 2187 12 (by decide) count19295 blockCount19295

private theorem count19551 : Nat.count (fun p => fastPrime p = true) 19551 = 2217 := by
  exact count_step 19423 128 19551 2199 18 (by decide) count19423 blockCount19423

private theorem count19679 : Nat.count (fun p => fastPrime p = true) 19679 = 2226 := by
  exact count_step 19551 128 19679 2217 9 (by decide) count19551 blockCount19551

private theorem count19807 : Nat.count (fun p => fastPrime p = true) 19807 = 2241 := by
  exact count_step 19679 128 19807 2226 15 (by decide) count19679 blockCount19679

private theorem count19935 : Nat.count (fun p => fastPrime p = true) 19935 = 2253 := by
  exact count_step 19807 128 19935 2241 12 (by decide) count19807 blockCount19807

private theorem count20063 : Nat.count (fun p => fastPrime p = true) 20063 = 2268 := by
  exact count_step 19935 128 20063 2253 15 (by decide) count19935 blockCount19935

private theorem count20191 : Nat.count (fun p => fastPrime p = true) 20191 = 2284 := by
  exact count_step 20063 128 20191 2268 16 (by decide) count20063 blockCount20063

private theorem count20319 : Nat.count (fun p => fastPrime p = true) 20319 = 2293 := by
  exact count_step 20191 128 20319 2284 9 (by decide) count20191 blockCount20191

private theorem count20447 : Nat.count (fun p => fastPrime p = true) 20447 = 2310 := by
  exact count_step 20319 128 20447 2293 17 (by decide) count20319 blockCount20319

private theorem count20575 : Nat.count (fun p => fastPrime p = true) 20575 = 2321 := by
  exact count_step 20447 128 20575 2310 11 (by decide) count20447 blockCount20447

private theorem count20703 : Nat.count (fun p => fastPrime p = true) 20703 = 2330 := by
  exact count_step 20575 128 20703 2321 9 (by decide) count20575 blockCount20575

private theorem count20831 : Nat.count (fun p => fastPrime p = true) 20831 = 2344 := by
  exact count_step 20703 128 20831 2330 14 (by decide) count20703 blockCount20703

private theorem count20959 : Nat.count (fun p => fastPrime p = true) 20959 = 2356 := by
  exact count_step 20831 128 20959 2344 12 (by decide) count20831 blockCount20831

private theorem count21087 : Nat.count (fun p => fastPrime p = true) 21087 = 2370 := by
  exact count_step 20959 128 21087 2356 14 (by decide) count20959 blockCount20959

private theorem count21215 : Nat.count (fun p => fastPrime p = true) 21215 = 2385 := by
  exact count_step 21087 128 21215 2370 15 (by decide) count21087 blockCount21087

private theorem count21343 : Nat.count (fun p => fastPrime p = true) 21343 = 2396 := by
  exact count_step 21215 128 21343 2385 11 (by decide) count21215 blockCount21215

private theorem count21471 : Nat.count (fun p => fastPrime p = true) 21471 = 2407 := by
  exact count_step 21343 128 21471 2396 11 (by decide) count21343 blockCount21343

private theorem count21599 : Nat.count (fun p => fastPrime p = true) 21599 = 2424 := by
  exact count_step 21471 128 21599 2407 17 (by decide) count21471 blockCount21471

private theorem count21727 : Nat.count (fun p => fastPrime p = true) 21727 = 2436 := by
  exact count_step 21599 128 21727 2424 12 (by decide) count21599 blockCount21599

private theorem count21855 : Nat.count (fun p => fastPrime p = true) 21855 = 2451 := by
  exact count_step 21727 128 21855 2436 15 (by decide) count21727 blockCount21727

private theorem count21983 : Nat.count (fun p => fastPrime p = true) 21983 = 2462 := by
  exact count_step 21855 128 21983 2451 11 (by decide) count21855 blockCount21855

private theorem count22111 : Nat.count (fun p => fastPrime p = true) 22111 = 2478 := by
  exact count_step 21983 128 22111 2462 16 (by decide) count21983 blockCount21983

private theorem count22239 : Nat.count (fun p => fastPrime p = true) 22239 = 2490 := by
  exact count_step 22111 128 22239 2478 12 (by decide) count22111 blockCount22111

private theorem count22367 : Nat.count (fun p => fastPrime p = true) 22367 = 2502 := by
  exact count_step 22239 128 22367 2490 12 (by decide) count22239 blockCount22239

private theorem count22495 : Nat.count (fun p => fastPrime p = true) 22495 = 2515 := by
  exact count_step 22367 128 22495 2502 13 (by decide) count22367 blockCount22367

private theorem count22623 : Nat.count (fun p => fastPrime p = true) 22623 = 2527 := by
  exact count_step 22495 128 22623 2515 12 (by decide) count22495 blockCount22495

private theorem count22751 : Nat.count (fun p => fastPrime p = true) 22751 = 2542 := by
  exact count_step 22623 128 22751 2527 15 (by decide) count22623 blockCount22623

private theorem count22879 : Nat.count (fun p => fastPrime p = true) 22879 = 2555 := by
  exact count_step 22751 128 22879 2542 13 (by decide) count22751 blockCount22751

private theorem count23007 : Nat.count (fun p => fastPrime p = true) 23007 = 2565 := by
  exact count_step 22879 128 23007 2555 10 (by decide) count22879 blockCount22879

private theorem count23135 : Nat.count (fun p => fastPrime p = true) 23135 = 2582 := by
  exact count_step 23007 128 23135 2565 17 (by decide) count23007 blockCount23007

private theorem count23263 : Nat.count (fun p => fastPrime p = true) 23263 = 2593 := by
  exact count_step 23135 128 23263 2582 11 (by decide) count23135 blockCount23135

private theorem count23391 : Nat.count (fun p => fastPrime p = true) 23391 = 2606 := by
  exact count_step 23263 128 23391 2593 13 (by decide) count23263 blockCount23263

private theorem count23519 : Nat.count (fun p => fastPrime p = true) 23519 = 2614 := by
  exact count_step 23391 128 23519 2606 8 (by decide) count23391 blockCount23391

private theorem count23647 : Nat.count (fun p => fastPrime p = true) 23647 = 2631 := by
  exact count_step 23519 128 23647 2614 17 (by decide) count23519 blockCount23519

private theorem count23775 : Nat.count (fun p => fastPrime p = true) 23775 = 2645 := by
  exact count_step 23647 128 23775 2631 14 (by decide) count23647 blockCount23647

private theorem count23903 : Nat.count (fun p => fastPrime p = true) 23903 = 2659 := by
  exact count_step 23775 128 23903 2645 14 (by decide) count23775 blockCount23775

private theorem count24031 : Nat.count (fun p => fastPrime p = true) 24031 = 2673 := by
  exact count_step 23903 128 24031 2659 14 (by decide) count23903 blockCount23903

private theorem count24159 : Nat.count (fun p => fastPrime p = true) 24159 = 2689 := by
  exact count_step 24031 128 24159 2673 16 (by decide) count24031 blockCount24031

private theorem count24287 : Nat.count (fun p => fastPrime p = true) 24287 = 2700 := by
  exact count_step 24159 128 24287 2689 11 (by decide) count24159 blockCount24159

private theorem count24415 : Nat.count (fun p => fastPrime p = true) 24415 = 2710 := by
  exact count_step 24287 128 24415 2700 10 (by decide) count24287 blockCount24287

private theorem count24543 : Nat.count (fun p => fastPrime p = true) 24543 = 2722 := by
  exact count_step 24415 128 24543 2710 12 (by decide) count24415 blockCount24415

private theorem count24671 : Nat.count (fun p => fastPrime p = true) 24671 = 2730 := by
  exact count_step 24543 128 24671 2722 8 (by decide) count24543 blockCount24543

private theorem count24799 : Nat.count (fun p => fastPrime p = true) 24799 = 2742 := by
  exact count_step 24671 128 24799 2730 12 (by decide) count24671 blockCount24671

private theorem count24927 : Nat.count (fun p => fastPrime p = true) 24927 = 2755 := by
  exact count_step 24799 128 24927 2742 13 (by decide) count24799 blockCount24799

private theorem count25055 : Nat.count (fun p => fastPrime p = true) 25055 = 2766 := by
  exact count_step 24927 128 25055 2755 11 (by decide) count24927 blockCount24927

private theorem count25183 : Nat.count (fun p => fastPrime p = true) 25183 = 2779 := by
  exact count_step 25055 128 25183 2766 13 (by decide) count25055 blockCount25055

private theorem count25311 : Nat.count (fun p => fastPrime p = true) 25311 = 2792 := by
  exact count_step 25183 128 25311 2779 13 (by decide) count25183 blockCount25183

private theorem count25439 : Nat.count (fun p => fastPrime p = true) 25439 = 2803 := by
  exact count_step 25311 128 25439 2792 11 (by decide) count25311 blockCount25311

private theorem count25567 : Nat.count (fun p => fastPrime p = true) 25567 = 2814 := by
  exact count_step 25439 128 25567 2803 11 (by decide) count25439 blockCount25439

private theorem count25695 : Nat.count (fun p => fastPrime p = true) 25695 = 2830 := by
  exact count_step 25567 128 25695 2814 16 (by decide) count25567 blockCount25567

private theorem count25823 : Nat.count (fun p => fastPrime p = true) 25823 = 2842 := by
  exact count_step 25695 128 25823 2830 12 (by decide) count25695 blockCount25695

private theorem count25951 : Nat.count (fun p => fastPrime p = true) 25951 = 2855 := by
  exact count_step 25823 128 25951 2842 13 (by decide) count25823 blockCount25823

private theorem count26079 : Nat.count (fun p => fastPrime p = true) 26079 = 2866 := by
  exact count_step 25951 128 26079 2855 11 (by decide) count25951 blockCount25951

private theorem count26207 : Nat.count (fun p => fastPrime p = true) 26207 = 2880 := by
  exact count_step 26079 128 26207 2866 14 (by decide) count26079 blockCount26079

private theorem count26335 : Nat.count (fun p => fastPrime p = true) 26335 = 2893 := by
  exact count_step 26207 128 26335 2880 13 (by decide) count26207 blockCount26207

private theorem count26463 : Nat.count (fun p => fastPrime p = true) 26463 = 2907 := by
  exact count_step 26335 128 26463 2893 14 (by decide) count26335 blockCount26335

private theorem count26591 : Nat.count (fun p => fastPrime p = true) 26591 = 2916 := by
  exact count_step 26463 128 26591 2907 9 (by decide) count26463 blockCount26463

private theorem count26719 : Nat.count (fun p => fastPrime p = true) 26719 = 2932 := by
  exact count_step 26591 128 26719 2916 16 (by decide) count26591 blockCount26591

private theorem count26847 : Nat.count (fun p => fastPrime p = true) 26847 = 2944 := by
  exact count_step 26719 128 26847 2932 12 (by decide) count26719 blockCount26719

private theorem count26975 : Nat.count (fun p => fastPrime p = true) 26975 = 2958 := by
  exact count_step 26847 128 26975 2944 14 (by decide) count26847 blockCount26847

private theorem count27103 : Nat.count (fun p => fastPrime p = true) 27103 = 2971 := by
  exact count_step 26975 128 27103 2958 13 (by decide) count26975 blockCount26975

private theorem count27231 : Nat.count (fun p => fastPrime p = true) 27231 = 2980 := by
  exact count_step 27103 128 27231 2971 9 (by decide) count27103 blockCount27103

private theorem count27359 : Nat.count (fun p => fastPrime p = true) 27359 = 2991 := by
  exact count_step 27231 128 27359 2980 11 (by decide) count27231 blockCount27231

private theorem count27487 : Nat.count (fun p => fastPrime p = true) 27487 = 3003 := by
  exact count_step 27359 128 27487 2991 12 (by decide) count27359 blockCount27359

private theorem count27615 : Nat.count (fun p => fastPrime p = true) 27615 = 3013 := by
  exact count_step 27487 128 27615 3003 10 (by decide) count27487 blockCount27487

private theorem count27743 : Nat.count (fun p => fastPrime p = true) 27743 = 3025 := by
  exact count_step 27615 128 27743 3013 12 (by decide) count27615 blockCount27615

private theorem count27871 : Nat.count (fun p => fastPrime p = true) 27871 = 3042 := by
  exact count_step 27743 128 27871 3025 17 (by decide) count27743 blockCount27743

private theorem count27999 : Nat.count (fun p => fastPrime p = true) 27999 = 3055 := by
  exact count_step 27871 128 27999 3042 13 (by decide) count27871 blockCount27871

private theorem count28127 : Nat.count (fun p => fastPrime p = true) 28127 = 3069 := by
  exact count_step 27999 128 28127 3055 14 (by decide) count27999 blockCount27999

private theorem count28255 : Nat.count (fun p => fastPrime p = true) 28255 = 3077 := by
  exact count_step 28127 128 28255 3069 8 (by decide) count28127 blockCount28127

private theorem count28383 : Nat.count (fun p => fastPrime p = true) 28383 = 3087 := by
  exact count_step 28255 128 28383 3077 10 (by decide) count28255 blockCount28255

private theorem count28511 : Nat.count (fun p => fastPrime p = true) 28511 = 3100 := by
  exact count_step 28383 128 28511 3087 13 (by decide) count28383 blockCount28383

private theorem count28639 : Nat.count (fun p => fastPrime p = true) 28639 = 3118 := by
  exact count_step 28511 128 28639 3100 18 (by decide) count28511 blockCount28511

private theorem count28767 : Nat.count (fun p => fastPrime p = true) 28767 = 3133 := by
  exact count_step 28639 128 28767 3118 15 (by decide) count28639 blockCount28639

private theorem count28895 : Nat.count (fun p => fastPrime p = true) 28895 = 3145 := by
  exact count_step 28767 128 28895 3133 12 (by decide) count28767 blockCount28767

private theorem count29023 : Nat.count (fun p => fastPrime p = true) 29023 = 3156 := by
  exact count_step 28895 128 29023 3145 11 (by decide) count28895 blockCount28895

private theorem count29151 : Nat.count (fun p => fastPrime p = true) 29151 = 3168 := by
  exact count_step 29023 128 29151 3156 12 (by decide) count29023 blockCount29023

private theorem count29279 : Nat.count (fun p => fastPrime p = true) 29279 = 3181 := by
  exact count_step 29151 128 29279 3168 13 (by decide) count29151 blockCount29151

private theorem count29407 : Nat.count (fun p => fastPrime p = true) 29407 = 3195 := by
  exact count_step 29279 128 29407 3181 14 (by decide) count29279 blockCount29279

private theorem count29535 : Nat.count (fun p => fastPrime p = true) 29535 = 3206 := by
  exact count_step 29407 128 29535 3195 11 (by decide) count29407 blockCount29407

private theorem count29663 : Nat.count (fun p => fastPrime p = true) 29663 = 3217 := by
  exact count_step 29535 128 29663 3206 11 (by decide) count29535 blockCount29535

private theorem count29791 : Nat.count (fun p => fastPrime p = true) 29791 = 3228 := by
  exact count_step 29663 128 29791 3217 11 (by decide) count29663 blockCount29663

private theorem count29919 : Nat.count (fun p => fastPrime p = true) 29919 = 3239 := by
  exact count_step 29791 128 29919 3228 11 (by decide) count29791 blockCount29791

private theorem count30047 : Nat.count (fun p => fastPrime p = true) 30047 = 3248 := by
  exact count_step 29919 128 30047 3239 9 (by decide) count29919 blockCount29919

private theorem count30175 : Nat.count (fun p => fastPrime p = true) 30175 = 3263 := by
  exact count_step 30047 128 30175 3248 15 (by decide) count30047 blockCount30047

private theorem count30303 : Nat.count (fun p => fastPrime p = true) 30303 = 3275 := by
  exact count_step 30175 128 30303 3263 12 (by decide) count30175 blockCount30175

private theorem count30431 : Nat.count (fun p => fastPrime p = true) 30431 = 3286 := by
  exact count_step 30303 128 30431 3275 11 (by decide) count30303 blockCount30303

private theorem count30559 : Nat.count (fun p => fastPrime p = true) 30559 = 3299 := by
  exact count_step 30431 128 30559 3286 13 (by decide) count30431 blockCount30431

private theorem count30687 : Nat.count (fun p => fastPrime p = true) 30687 = 3309 := by
  exact count_step 30559 128 30687 3299 10 (by decide) count30559 blockCount30559

private theorem count30815 : Nat.count (fun p => fastPrime p = true) 30815 = 3321 := by
  exact count_step 30687 128 30815 3309 12 (by decide) count30687 blockCount30687

private theorem count30943 : Nat.count (fun p => fastPrime p = true) 30943 = 3336 := by
  exact count_step 30815 128 30943 3321 15 (by decide) count30815 blockCount30815

private theorem count31071 : Nat.count (fun p => fastPrime p = true) 31071 = 3347 := by
  exact count_step 30943 128 31071 3336 11 (by decide) count30943 blockCount30943

private theorem count31199 : Nat.count (fun p => fastPrime p = true) 31199 = 3362 := by
  exact count_step 31071 128 31199 3347 15 (by decide) count31071 blockCount31071

private theorem count31327 : Nat.count (fun p => fastPrime p = true) 31327 = 3376 := by
  exact count_step 31199 128 31327 3362 14 (by decide) count31199 blockCount31199

private theorem count31455 : Nat.count (fun p => fastPrime p = true) 31455 = 3385 := by
  exact count_step 31327 128 31455 3376 9 (by decide) count31327 blockCount31327

private theorem count31583 : Nat.count (fun p => fastPrime p = true) 31583 = 3398 := by
  exact count_step 31455 128 31583 3385 13 (by decide) count31455 blockCount31455

private theorem count31711 : Nat.count (fun p => fastPrime p = true) 31711 = 3409 := by
  exact count_step 31583 128 31711 3398 11 (by decide) count31583 blockCount31583

private theorem count31839 : Nat.count (fun p => fastPrime p = true) 31839 = 3420 := by
  exact count_step 31711 128 31839 3409 11 (by decide) count31711 blockCount31711

private theorem count31967 : Nat.count (fun p => fastPrime p = true) 31967 = 3429 := by
  exact count_step 31839 128 31967 3420 9 (by decide) count31839 blockCount31839

private theorem count32095 : Nat.count (fun p => fastPrime p = true) 32095 = 3444 := by
  exact count_step 31967 128 32095 3429 15 (by decide) count31967 blockCount31967

private theorem count32223 : Nat.count (fun p => fastPrime p = true) 32223 = 3456 := by
  exact count_step 32095 128 32223 3444 12 (by decide) count32095 blockCount32095

private theorem count32351 : Nat.count (fun p => fastPrime p = true) 32351 = 3469 := by
  exact count_step 32223 128 32351 3456 13 (by decide) count32223 blockCount32223

private theorem count32479 : Nat.count (fun p => fastPrime p = true) 32479 = 3484 := by
  exact count_step 32351 128 32479 3469 15 (by decide) count32351 blockCount32351

private theorem count32607 : Nat.count (fun p => fastPrime p = true) 32607 = 3499 := by
  exact count_step 32479 128 32607 3484 15 (by decide) count32479 blockCount32479

private theorem count32735 : Nat.count (fun p => fastPrime p = true) 32735 = 3511 := by
  exact count_step 32607 128 32735 3499 12 (by decide) count32607 blockCount32607

private theorem count32863 : Nat.count (fun p => fastPrime p = true) 32863 = 3523 := by
  exact count_step 32735 128 32863 3511 12 (by decide) count32735 blockCount32735

private theorem count32991 : Nat.count (fun p => fastPrime p = true) 32991 = 3536 := by
  exact count_step 32863 128 32991 3523 13 (by decide) count32863 blockCount32863

private theorem count33119 : Nat.count (fun p => fastPrime p = true) 33119 = 3550 := by
  exact count_step 32991 128 33119 3536 14 (by decide) count32991 blockCount32991

private theorem count33247 : Nat.count (fun p => fastPrime p = true) 33247 = 3561 := by
  exact count_step 33119 128 33247 3550 11 (by decide) count33119 blockCount33119

private theorem count33375 : Nat.count (fun p => fastPrime p = true) 33375 = 3574 := by
  exact count_step 33247 128 33375 3561 13 (by decide) count33247 blockCount33247

private theorem count33503 : Nat.count (fun p => fastPrime p = true) 33503 = 3586 := by
  exact count_step 33375 128 33503 3574 12 (by decide) count33375 blockCount33375

private theorem count33631 : Nat.count (fun p => fastPrime p = true) 33631 = 3604 := by
  exact count_step 33503 128 33631 3586 18 (by decide) count33503 blockCount33503

private theorem count33759 : Nat.count (fun p => fastPrime p = true) 33759 = 3615 := by
  exact count_step 33631 128 33759 3604 11 (by decide) count33631 blockCount33631

private theorem count33887 : Nat.count (fun p => fastPrime p = true) 33887 = 3628 := by
  exact count_step 33759 128 33887 3615 13 (by decide) count33759 blockCount33759

private theorem count34015 : Nat.count (fun p => fastPrime p = true) 34015 = 3638 := by
  exact count_step 33887 128 34015 3628 10 (by decide) count33887 blockCount33887

private theorem count34143 : Nat.count (fun p => fastPrime p = true) 34143 = 3648 := by
  exact count_step 34015 128 34143 3638 10 (by decide) count34015 blockCount34015

private theorem count34271 : Nat.count (fun p => fastPrime p = true) 34271 = 3661 := by
  exact count_step 34143 128 34271 3648 13 (by decide) count34143 blockCount34143

private theorem count34399 : Nat.count (fun p => fastPrime p = true) 34399 = 3675 := by
  exact count_step 34271 128 34399 3661 14 (by decide) count34271 blockCount34271

private theorem count34527 : Nat.count (fun p => fastPrime p = true) 34527 = 3689 := by
  exact count_step 34399 128 34527 3675 14 (by decide) count34399 blockCount34399

private theorem count34655 : Nat.count (fun p => fastPrime p = true) 34655 = 3701 := by
  exact count_step 34527 128 34655 3689 12 (by decide) count34527 blockCount34527

private theorem count34783 : Nat.count (fun p => fastPrime p = true) 34783 = 3715 := by
  exact count_step 34655 128 34783 3701 14 (by decide) count34655 blockCount34655

private theorem count34911 : Nat.count (fun p => fastPrime p = true) 34911 = 3725 := by
  exact count_step 34783 128 34911 3715 10 (by decide) count34783 blockCount34783

private theorem count35039 : Nat.count (fun p => fastPrime p = true) 35039 = 3734 := by
  exact count_step 34911 128 35039 3725 9 (by decide) count34911 blockCount34911

private theorem count35167 : Nat.count (fun p => fastPrime p = true) 35167 = 3750 := by
  exact count_step 35039 128 35167 3734 16 (by decide) count35039 blockCount35039

private theorem count35295 : Nat.count (fun p => fastPrime p = true) 35295 = 3760 := by
  exact count_step 35167 128 35295 3750 10 (by decide) count35167 blockCount35167

private theorem count35423 : Nat.count (fun p => fastPrime p = true) 35423 = 3772 := by
  exact count_step 35295 128 35423 3760 12 (by decide) count35295 blockCount35295

private theorem count35551 : Nat.count (fun p => fastPrime p = true) 35551 = 3786 := by
  exact count_step 35423 128 35551 3772 14 (by decide) count35423 blockCount35423

private theorem count35679 : Nat.count (fun p => fastPrime p = true) 35679 = 3795 := by
  exact count_step 35551 128 35679 3786 9 (by decide) count35551 blockCount35551

private theorem count35807 : Nat.count (fun p => fastPrime p = true) 35807 = 3804 := by
  exact count_step 35679 128 35807 3795 9 (by decide) count35679 blockCount35679

private theorem count35935 : Nat.count (fun p => fastPrime p = true) 35935 = 3817 := by
  exact count_step 35807 128 35935 3804 13 (by decide) count35807 blockCount35807

private theorem count36063 : Nat.count (fun p => fastPrime p = true) 36063 = 3830 := by
  exact count_step 35935 128 36063 3817 13 (by decide) count35935 blockCount35935

private theorem count36191 : Nat.count (fun p => fastPrime p = true) 36191 = 3841 := by
  exact count_step 36063 128 36191 3830 11 (by decide) count36063 blockCount36063

private theorem count36319 : Nat.count (fun p => fastPrime p = true) 36319 = 3854 := by
  exact count_step 36191 128 36319 3841 13 (by decide) count36191 blockCount36191

private theorem count36447 : Nat.count (fun p => fastPrime p = true) 36447 = 3862 := by
  exact count_step 36319 128 36447 3854 8 (by decide) count36319 blockCount36319

private theorem count36575 : Nat.count (fun p => fastPrime p = true) 36575 = 3878 := by
  exact count_step 36447 128 36575 3862 16 (by decide) count36447 blockCount36447

private theorem count36703 : Nat.count (fun p => fastPrime p = true) 36703 = 3891 := by
  exact count_step 36575 128 36703 3878 13 (by decide) count36575 blockCount36575

private theorem count36831 : Nat.count (fun p => fastPrime p = true) 36831 = 3905 := by
  exact count_step 36703 128 36831 3891 14 (by decide) count36703 blockCount36703

private theorem count36959 : Nat.count (fun p => fastPrime p = true) 36959 = 3920 := by
  exact count_step 36831 128 36959 3905 15 (by decide) count36831 blockCount36831

private theorem count37087 : Nat.count (fun p => fastPrime p = true) 37087 = 3931 := by
  exact count_step 36959 128 37087 3920 11 (by decide) count36959 blockCount36959

private theorem count37215 : Nat.count (fun p => fastPrime p = true) 37215 = 3942 := by
  exact count_step 37087 128 37215 3931 11 (by decide) count37087 blockCount37087

private theorem count37343 : Nat.count (fun p => fastPrime p = true) 37343 = 3954 := by
  exact count_step 37215 128 37343 3942 12 (by decide) count37215 blockCount37215

private theorem count37471 : Nat.count (fun p => fastPrime p = true) 37471 = 3965 := by
  exact count_step 37343 128 37471 3954 11 (by decide) count37343 blockCount37343

private theorem count37599 : Nat.count (fun p => fastPrime p = true) 37599 = 3983 := by
  exact count_step 37471 128 37599 3965 18 (by decide) count37471 blockCount37471

private theorem count37727 : Nat.count (fun p => fastPrime p = true) 37727 = 3994 := by
  exact count_step 37599 128 37727 3983 11 (by decide) count37599 blockCount37599

private theorem count37855 : Nat.count (fun p => fastPrime p = true) 37855 = 4003 := by
  exact count_step 37727 128 37855 3994 9 (by decide) count37727 blockCount37727

private theorem count37983 : Nat.count (fun p => fastPrime p = true) 37983 = 4013 := by
  exact count_step 37855 128 37983 4003 10 (by decide) count37855 blockCount37855

private theorem count38111 : Nat.count (fun p => fastPrime p = true) 38111 = 4023 := by
  exact count_step 37983 128 38111 4013 10 (by decide) count37983 blockCount37983

private theorem count38239 : Nat.count (fun p => fastPrime p = true) 38239 = 4036 := by
  exact count_step 38111 128 38239 4023 13 (by decide) count38111 blockCount38111

private theorem count38367 : Nat.count (fun p => fastPrime p = true) 38367 = 4049 := by
  exact count_step 38239 128 38367 4036 13 (by decide) count38239 blockCount38239

private theorem count38495 : Nat.count (fun p => fastPrime p = true) 38495 = 4058 := by
  exact count_step 38367 128 38495 4049 9 (by decide) count38367 blockCount38367

private theorem count38623 : Nat.count (fun p => fastPrime p = true) 38623 = 4068 := by
  exact count_step 38495 128 38623 4058 10 (by decide) count38495 blockCount38495

private theorem count38751 : Nat.count (fun p => fastPrime p = true) 38751 = 4085 := by
  exact count_step 38623 128 38751 4068 17 (by decide) count38623 blockCount38623

private theorem count38879 : Nat.count (fun p => fastPrime p = true) 38879 = 4096 := by
  exact count_step 38751 128 38879 4085 11 (by decide) count38751 blockCount38751

private theorem count39007 : Nat.count (fun p => fastPrime p = true) 39007 = 4107 := by
  exact count_step 38879 128 39007 4096 11 (by decide) count38879 blockCount38879

private theorem count39135 : Nat.count (fun p => fastPrime p = true) 39135 = 4120 := by
  exact count_step 39007 128 39135 4107 13 (by decide) count39007 blockCount39007

private theorem count39263 : Nat.count (fun p => fastPrime p = true) 39263 = 4135 := by
  exact count_step 39135 128 39263 4120 15 (by decide) count39135 blockCount39135

private theorem count39391 : Nat.count (fun p => fastPrime p = true) 39391 = 4147 := by
  exact count_step 39263 128 39391 4135 12 (by decide) count39263 blockCount39263

private theorem count39519 : Nat.count (fun p => fastPrime p = true) 39519 = 4158 := by
  exact count_step 39391 128 39519 4147 11 (by decide) count39391 blockCount39391

private theorem count39647 : Nat.count (fun p => fastPrime p = true) 39647 = 4168 := by
  exact count_step 39519 128 39647 4158 10 (by decide) count39519 blockCount39519

private theorem count39775 : Nat.count (fun p => fastPrime p = true) 39775 = 4180 := by
  exact count_step 39647 128 39775 4168 12 (by decide) count39647 blockCount39647

private theorem count39903 : Nat.count (fun p => fastPrime p = true) 39903 = 4196 := by
  exact count_step 39775 128 39903 4180 16 (by decide) count39775 blockCount39775

private theorem count40031 : Nat.count (fun p => fastPrime p = true) 40031 = 4205 := by
  exact count_step 39903 128 40031 4196 9 (by decide) count39903 blockCount39903

private theorem count40159 : Nat.count (fun p => fastPrime p = true) 40159 = 4218 := by
  exact count_step 40031 128 40159 4205 13 (by decide) count40031 blockCount40031

private theorem count40287 : Nat.count (fun p => fastPrime p = true) 40287 = 4230 := by
  exact count_step 40159 128 40287 4218 12 (by decide) count40159 blockCount40159

private theorem count40415 : Nat.count (fun p => fastPrime p = true) 40415 = 4236 := by
  exact count_step 40287 128 40415 4230 6 (by decide) count40287 blockCount40287

private theorem count40543 : Nat.count (fun p => fastPrime p = true) 40543 = 4250 := by
  exact count_step 40415 128 40543 4236 14 (by decide) count40415 blockCount40415

private theorem count40671 : Nat.count (fun p => fastPrime p = true) 40671 = 4260 := by
  exact count_step 40543 128 40671 4250 10 (by decide) count40543 blockCount40543

private theorem count40799 : Nat.count (fun p => fastPrime p = true) 40799 = 4270 := by
  exact count_step 40671 128 40799 4260 10 (by decide) count40671 blockCount40671

private theorem count40927 : Nat.count (fun p => fastPrime p = true) 40927 = 4284 := by
  exact count_step 40799 128 40927 4270 14 (by decide) count40799 blockCount40799

private theorem count41055 : Nat.count (fun p => fastPrime p = true) 41055 = 4297 := by
  exact count_step 40927 128 41055 4284 13 (by decide) count40927 blockCount40927

private theorem count41183 : Nat.count (fun p => fastPrime p = true) 41183 = 4309 := by
  exact count_step 41055 128 41183 4297 12 (by decide) count41055 blockCount41055

private theorem count41311 : Nat.count (fun p => fastPrime p = true) 41311 = 4324 := by
  exact count_step 41183 128 41311 4309 15 (by decide) count41183 blockCount41183

private theorem count41439 : Nat.count (fun p => fastPrime p = true) 41439 = 4334 := by
  exact count_step 41311 128 41439 4324 10 (by decide) count41311 blockCount41311

private theorem count41567 : Nat.count (fun p => fastPrime p = true) 41567 = 4346 := by
  exact count_step 41439 128 41567 4334 12 (by decide) count41439 blockCount41439

private theorem count41695 : Nat.count (fun p => fastPrime p = true) 41695 = 4362 := by
  exact count_step 41567 128 41695 4346 16 (by decide) count41567 blockCount41567

private theorem count41823 : Nat.count (fun p => fastPrime p = true) 41823 = 4372 := by
  exact count_step 41695 128 41823 4362 10 (by decide) count41695 blockCount41695

private theorem count41951 : Nat.count (fun p => fastPrime p = true) 41951 = 4385 := by
  exact count_step 41823 128 41951 4372 13 (by decide) count41823 blockCount41823

private theorem count42079 : Nat.count (fun p => fastPrime p = true) 42079 = 4400 := by
  exact count_step 41951 128 42079 4385 15 (by decide) count41951 blockCount41951

private theorem count42207 : Nat.count (fun p => fastPrime p = true) 42207 = 4412 := by
  exact count_step 42079 128 42207 4400 12 (by decide) count42079 blockCount42079

private theorem count42335 : Nat.count (fun p => fastPrime p = true) 42335 = 4425 := by
  exact count_step 42207 128 42335 4412 13 (by decide) count42207 blockCount42207

private theorem count42463 : Nat.count (fun p => fastPrime p = true) 42463 = 4441 := by
  exact count_step 42335 128 42463 4425 16 (by decide) count42335 blockCount42335

private theorem count42591 : Nat.count (fun p => fastPrime p = true) 42591 = 4454 := by
  exact count_step 42463 128 42591 4441 13 (by decide) count42463 blockCount42463

private theorem count42719 : Nat.count (fun p => fastPrime p = true) 42719 = 4466 := by
  exact count_step 42591 128 42719 4454 12 (by decide) count42591 blockCount42591

private theorem count42847 : Nat.count (fun p => fastPrime p = true) 42847 = 4480 := by
  exact count_step 42719 128 42847 4466 14 (by decide) count42719 blockCount42719

private theorem count42975 : Nat.count (fun p => fastPrime p = true) 42975 = 4492 := by
  exact count_step 42847 128 42975 4480 12 (by decide) count42847 blockCount42847

private theorem count43103 : Nat.count (fun p => fastPrime p = true) 43103 = 4503 := by
  exact count_step 42975 128 43103 4492 11 (by decide) count42975 blockCount42975

private theorem count43231 : Nat.count (fun p => fastPrime p = true) 43231 = 4513 := by
  exact count_step 43103 128 43231 4503 10 (by decide) count43103 blockCount43103

private theorem count43359 : Nat.count (fun p => fastPrime p = true) 43359 = 4522 := by
  exact count_step 43231 128 43359 4513 9 (by decide) count43231 blockCount43231

private theorem count43487 : Nat.count (fun p => fastPrime p = true) 43487 = 4532 := by
  exact count_step 43359 128 43487 4522 10 (by decide) count43359 blockCount43359

private theorem count43615 : Nat.count (fun p => fastPrime p = true) 43615 = 4545 := by
  exact count_step 43487 128 43615 4532 13 (by decide) count43487 blockCount43487

private theorem count43743 : Nat.count (fun p => fastPrime p = true) 43743 = 4555 := by
  exact count_step 43615 128 43743 4545 10 (by decide) count43615 blockCount43615

private theorem count43871 : Nat.count (fun p => fastPrime p = true) 43871 = 4566 := by
  exact count_step 43743 128 43871 4555 11 (by decide) count43743 blockCount43743

private theorem count43999 : Nat.count (fun p => fastPrime p = true) 43999 = 4579 := by
  exact count_step 43871 128 43999 4566 13 (by decide) count43871 blockCount43871

private theorem count44127 : Nat.count (fun p => fastPrime p = true) 44127 = 4593 := by
  exact count_step 43999 128 44127 4579 14 (by decide) count43999 blockCount43999

private theorem count44255 : Nat.count (fun p => fastPrime p = true) 44255 = 4604 := by
  exact count_step 44127 128 44255 4593 11 (by decide) count44127 blockCount44127

private theorem count44383 : Nat.count (fun p => fastPrime p = true) 44383 = 4616 := by
  exact count_step 44255 128 44383 4604 12 (by decide) count44255 blockCount44255

private theorem count44511 : Nat.count (fun p => fastPrime p = true) 44511 = 4626 := by
  exact count_step 44383 128 44511 4616 10 (by decide) count44383 blockCount44383

private theorem count44639 : Nat.count (fun p => fastPrime p = true) 44639 = 4639 := by
  exact count_step 44511 128 44639 4626 13 (by decide) count44511 blockCount44511

private theorem count44767 : Nat.count (fun p => fastPrime p = true) 44767 = 4651 := by
  exact count_step 44639 128 44767 4639 12 (by decide) count44639 blockCount44639

private theorem count44895 : Nat.count (fun p => fastPrime p = true) 44895 = 4665 := by
  exact count_step 44767 128 44895 4651 14 (by decide) count44767 blockCount44767

private theorem count45023 : Nat.count (fun p => fastPrime p = true) 45023 = 4677 := by
  exact count_step 44895 128 45023 4665 12 (by decide) count44895 blockCount44895

private theorem count45151 : Nat.count (fun p => fastPrime p = true) 45151 = 4687 := by
  exact count_step 45023 128 45151 4677 10 (by decide) count45023 blockCount45023

private theorem count45279 : Nat.count (fun p => fastPrime p = true) 45279 = 4696 := by
  exact count_step 45151 128 45279 4687 9 (by decide) count45151 blockCount45151

private theorem count45407 : Nat.count (fun p => fastPrime p = true) 45407 = 4710 := by
  exact count_step 45279 128 45407 4696 14 (by decide) count45279 blockCount45279

private theorem count45535 : Nat.count (fun p => fastPrime p = true) 45535 = 4720 := by
  exact count_step 45407 128 45535 4710 10 (by decide) count45407 blockCount45407

private theorem count45663 : Nat.count (fun p => fastPrime p = true) 45663 = 4731 := by
  exact count_step 45535 128 45663 4720 11 (by decide) count45535 blockCount45535

private theorem count45791 : Nat.count (fun p => fastPrime p = true) 45791 = 4743 := by
  exact count_step 45663 128 45791 4731 12 (by decide) count45663 blockCount45663

private theorem count45919 : Nat.count (fun p => fastPrime p = true) 45919 = 4754 := by
  exact count_step 45791 128 45919 4743 11 (by decide) count45791 blockCount45791

private theorem count46047 : Nat.count (fun p => fastPrime p = true) 46047 = 4763 := by
  exact count_step 45919 128 46047 4754 9 (by decide) count45919 blockCount45919

private theorem count46175 : Nat.count (fun p => fastPrime p = true) 46175 = 4776 := by
  exact count_step 46047 128 46175 4763 13 (by decide) count46047 blockCount46047

private theorem count46303 : Nat.count (fun p => fastPrime p = true) 46303 = 4788 := by
  exact count_step 46175 128 46303 4776 12 (by decide) count46175 blockCount46175

private theorem count46431 : Nat.count (fun p => fastPrime p = true) 46431 = 4797 := by
  exact count_step 46303 128 46431 4788 9 (by decide) count46303 blockCount46303

private theorem count46559 : Nat.count (fun p => fastPrime p = true) 46559 = 4810 := by
  exact count_step 46431 128 46559 4797 13 (by decide) count46431 blockCount46431

private theorem count46643 : Nat.count (fun p => fastPrime p = true) 46643 = 4819 := by
  exact count_step 46559 84 46643 4810 9 (by decide) count46559 blockCount46559

private theorem count46644 : Nat.count (fun p => fastPrime p = true) 46644 = 4820 := by
  exact count_step 46643 1 46644 4819 1 (by decide) count46643 blockCount46643

private theorem count46772 : Nat.count (fun p => fastPrime p = true) 46772 = 4834 := by
  exact count_step 46644 128 46772 4820 14 (by decide) count46644 blockCount46644

private theorem count46900 : Nat.count (fun p => fastPrime p = true) 46900 = 4845 := by
  exact count_step 46772 128 46900 4834 11 (by decide) count46772 blockCount46772

private theorem count47028 : Nat.count (fun p => fastPrime p = true) 47028 = 4852 := by
  exact count_step 46900 128 47028 4845 7 (by decide) count46900 blockCount46900

private theorem count47156 : Nat.count (fun p => fastPrime p = true) 47156 = 4866 := by
  exact count_step 47028 128 47156 4852 14 (by decide) count47028 blockCount47028

private theorem count47284 : Nat.count (fun p => fastPrime p = true) 47284 = 4874 := by
  exact count_step 47156 128 47284 4866 8 (by decide) count47156 blockCount47156

private theorem count47412 : Nat.count (fun p => fastPrime p = true) 47412 = 4888 := by
  exact count_step 47284 128 47412 4874 14 (by decide) count47284 blockCount47284

private theorem count47540 : Nat.count (fun p => fastPrime p = true) 47540 = 4901 := by
  exact count_step 47412 128 47540 4888 13 (by decide) count47412 blockCount47412

private theorem count47668 : Nat.count (fun p => fastPrime p = true) 47668 = 4914 := by
  exact count_step 47540 128 47668 4901 13 (by decide) count47540 blockCount47540

private theorem count47796 : Nat.count (fun p => fastPrime p = true) 47796 = 4926 := by
  exact count_step 47668 128 47796 4914 12 (by decide) count47668 blockCount47668

private theorem count47924 : Nat.count (fun p => fastPrime p = true) 47924 = 4938 := by
  exact count_step 47796 128 47924 4926 12 (by decide) count47796 blockCount47796

private theorem count48052 : Nat.count (fun p => fastPrime p = true) 48052 = 4950 := by
  exact count_step 47924 128 48052 4938 12 (by decide) count47924 blockCount47924

private theorem count48180 : Nat.count (fun p => fastPrime p = true) 48180 = 4960 := by
  exact count_step 48052 128 48180 4950 10 (by decide) count48052 blockCount48052

private theorem count48308 : Nat.count (fun p => fastPrime p = true) 48308 = 4970 := by
  exact count_step 48180 128 48308 4960 10 (by decide) count48180 blockCount48180

private theorem count48436 : Nat.count (fun p => fastPrime p = true) 48436 = 4981 := by
  exact count_step 48308 128 48436 4970 11 (by decide) count48308 blockCount48308

private theorem count48564 : Nat.count (fun p => fastPrime p = true) 48564 = 4996 := by
  exact count_step 48436 128 48564 4981 15 (by decide) count48436 blockCount48436

private theorem count48692 : Nat.count (fun p => fastPrime p = true) 48692 = 5008 := by
  exact count_step 48564 128 48692 4996 12 (by decide) count48564 blockCount48564

private theorem count48820 : Nat.count (fun p => fastPrime p = true) 48820 = 5020 := by
  exact count_step 48692 128 48820 5008 12 (by decide) count48692 blockCount48692

private theorem count48948 : Nat.count (fun p => fastPrime p = true) 48948 = 5031 := by
  exact count_step 48820 128 48948 5020 11 (by decide) count48820 blockCount48820

private theorem count49076 : Nat.count (fun p => fastPrime p = true) 49076 = 5044 := by
  exact count_step 48948 128 49076 5031 13 (by decide) count48948 blockCount48948

private theorem count49204 : Nat.count (fun p => fastPrime p = true) 49204 = 5058 := by
  exact count_step 49076 128 49204 5044 14 (by decide) count49076 blockCount49076

private theorem count49253 : Nat.count (fun p => fastPrime p = true) 49253 = 5061 := by
  exact count_step 49204 49 49253 5058 3 (by decide) count49204 blockCount49204

private theorem count49254 : Nat.count (fun p => fastPrime p = true) 49254 = 5062 := by
  exact count_step 49253 1 49254 5061 1 (by decide) count49253 blockCount49253

private theorem count49382 : Nat.count (fun p => fastPrime p = true) 49382 = 5073 := by
  exact count_step 49254 128 49382 5062 11 (by decide) count49254 blockCount49254

private theorem count49510 : Nat.count (fun p => fastPrime p = true) 49510 = 5086 := by
  exact count_step 49382 128 49510 5073 13 (by decide) count49382 blockCount49382

private theorem count49638 : Nat.count (fun p => fastPrime p = true) 49638 = 5098 := by
  exact count_step 49510 128 49638 5086 12 (by decide) count49510 blockCount49510

private theorem count49766 : Nat.count (fun p => fastPrime p = true) 49766 = 5110 := by
  exact count_step 49638 128 49766 5098 12 (by decide) count49638 blockCount49638

private theorem count49894 : Nat.count (fun p => fastPrime p = true) 49894 = 5123 := by
  exact count_step 49766 128 49894 5110 13 (by decide) count49766 blockCount49766

private theorem count50022 : Nat.count (fun p => fastPrime p = true) 50022 = 5134 := by
  exact count_step 49894 128 50022 5123 11 (by decide) count49894 blockCount49894

private theorem count50150 : Nat.count (fun p => fastPrime p = true) 50150 = 5150 := by
  exact count_step 50022 128 50150 5134 16 (by decide) count50022 blockCount50022

private theorem count50278 : Nat.count (fun p => fastPrime p = true) 50278 = 5160 := by
  exact count_step 50150 128 50278 5150 10 (by decide) count50150 blockCount50150

private theorem count50406 : Nat.count (fun p => fastPrime p = true) 50406 = 5172 := by
  exact count_step 50278 128 50406 5160 12 (by decide) count50278 blockCount50278

private theorem count50534 : Nat.count (fun p => fastPrime p = true) 50534 = 5182 := by
  exact count_step 50406 128 50534 5172 10 (by decide) count50406 blockCount50406

private theorem count50662 : Nat.count (fun p => fastPrime p = true) 50662 = 5194 := by
  exact count_step 50534 128 50662 5182 12 (by decide) count50534 blockCount50534

private theorem count50790 : Nat.count (fun p => fastPrime p = true) 50790 = 5204 := by
  exact count_step 50662 128 50790 5194 10 (by decide) count50662 blockCount50662

private theorem count50918 : Nat.count (fun p => fastPrime p = true) 50918 = 5214 := by
  exact count_step 50790 128 50918 5204 10 (by decide) count50790 blockCount50790

private theorem count51046 : Nat.count (fun p => fastPrime p = true) 51046 = 5225 := by
  exact count_step 50918 128 51046 5214 11 (by decide) count50918 blockCount50918

private theorem count51174 : Nat.count (fun p => fastPrime p = true) 51174 = 5236 := by
  exact count_step 51046 128 51174 5225 11 (by decide) count51046 blockCount51046

private theorem count51302 : Nat.count (fun p => fastPrime p = true) 51302 = 5248 := by
  exact count_step 51174 128 51302 5236 12 (by decide) count51174 blockCount51174

private theorem count51430 : Nat.count (fun p => fastPrime p = true) 51430 = 5261 := by
  exact count_step 51302 128 51430 5248 13 (by decide) count51302 blockCount51302

private theorem count51558 : Nat.count (fun p => fastPrime p = true) 51558 = 5276 := by
  exact count_step 51430 128 51558 5261 15 (by decide) count51430 blockCount51430

private theorem count51686 : Nat.count (fun p => fastPrime p = true) 51686 = 5290 := by
  exact count_step 51558 128 51686 5276 14 (by decide) count51558 blockCount51558

private theorem count51814 : Nat.count (fun p => fastPrime p = true) 51814 = 5300 := by
  exact count_step 51686 128 51814 5290 10 (by decide) count51686 blockCount51686

private theorem count51827 : Nat.count (fun p => fastPrime p = true) 51827 = 5301 := by
  exact count_step 51814 13 51827 5300 1 (by decide) count51814 blockCount51814

private theorem count51828 : Nat.count (fun p => fastPrime p = true) 51828 = 5302 := by
  exact count_step 51827 1 51828 5301 1 (by decide) count51827 blockCount51827

theorem prime_count_113 : Nat.count Nat.Prime 113 = 29 := by
  rw [countFast 113 (by decide), count113]

theorem prime_count_127 : Nat.count Nat.Prime 127 = 30 := by
  rw [countFast 127 (by decide), count127]

theorem prime_count_199 : Nat.count Nat.Prime 199 = 45 := by
  rw [countFast 199 (by decide), count199]

theorem prime_count_211 : Nat.count Nat.Prime 211 = 46 := by
  rw [countFast 211 (by decide), count211]

theorem prime_count_223 : Nat.count Nat.Prime 223 = 47 := by
  rw [countFast 223 (by decide), count223]

theorem prime_count_46643 : Nat.count Nat.Prime 46643 = 4819 := by
  rw [countFast 46643 (by decide), count46643]

theorem prime_count_46644 : Nat.count Nat.Prime 46644 = 4820 := by
  rw [countFast 46644 (by decide), count46644]

theorem prime_count_49253 : Nat.count Nat.Prime 49253 = 5061 := by
  rw [countFast 49253 (by decide), count49253]

theorem prime_count_49254 : Nat.count Nat.Prime 49254 = 5062 := by
  rw [countFast 49254 (by decide), count49254]

theorem prime_count_51827 : Nat.count Nat.Prime 51827 = 5301 := by
  rw [countFast 51827 (by decide), count51827]

theorem prime_count_51828 : Nat.count Nat.Prime 51828 = 5302 := by
  rw [countFast 51828 (by decide), count51828]

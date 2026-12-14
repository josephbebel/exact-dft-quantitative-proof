-- Kernel checks of shift case 2: each `checkAt` by `decide +kernel` through `checkAt_of_fast`,
-- the link inequalities by `decide +kernel`, combined into `caseD2_ok`.
import Submission.Selector.PriceFast
import Submission.Selector.PriceData.Rate
import Submission.Selector.PriceData.TarOf
import Submission.Selector.PriceData.Rows.C2

namespace Selector

theorem C2R2g1653_ok :
    checkAt tarOf 2 2 1653 false c2R2 [] certRate = true :=
  checkAt_of_fast (by decide +kernel)

theorem C2R2g1764_ok :
    checkAt tarOf 2 2 1764 false c2R2 [] certRate = true :=
  checkAt_of_fast (by decide +kernel)

theorem C2R3_ok :
    checkAt tarOf 2 3 1665 false c2R3 [] certRate = true :=
  checkAt_of_fast (by decide +kernel)

theorem C2R4_ok :
    checkAt tarOf 2 4 1665 false c2R4 [] certRate = true :=
  checkAt_of_fast (by decide +kernel)

theorem c2L0H_ok :
    checkAt tarOf 2 7 1665 false c2L0.high (highExtra c2L0.pairs) c2L0.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c2L0S3_ok :
    checkAt tarOf 2 3 1669 true c2L0S3 [] (203032203070205330650362461 / 2214936576000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c2L0S4_ok :
    checkAt tarOf 2 4 1669 true c2L0S4 [] (22839389905766780345812620113 / 249180364800000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c2L1H_ok :
    checkAt tarOf 2 7 1669 false c2L1.high (highExtra c2L1.pairs) c2L1.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c2L1S3_ok :
    checkAt tarOf 2 3 1673 true c2L1S3 [] (719988753650481 / 7812500000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c2L1S4_ok :
    checkAt tarOf 2 4 1673 true c2L1S4 [] (5115326091412656158373745121 / 55506124800000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c2L2H_ok :
    checkAt tarOf 2 7 1673 false c2L2.high (highExtra c2L2.pairs) c2L2.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c2L2S3_ok :
    checkAt tarOf 2 3 1678 true c2L2S3 [] (90612444600029581145372747 / 978609600000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c2L2S4_ok :
    checkAt tarOf 2 4 1678 true c2L2S4 [] (604160514076692235134804697 / 6524064000000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c2L3H_ok :
    checkAt tarOf 2 7 1678 false c2L3.high (highExtra c2L3.pairs) c2L3.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c2L3S3_ok :
    checkAt tarOf 2 3 1684 true c2L3S3 [] (16140100929572645663732753 / 172441600000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c2L3S4_ok :
    checkAt tarOf 2 4 1684 true c2L3S4 [] (2017294868158297625224677 / 21555200000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c2L4H_ok :
    checkAt tarOf 2 7 1684 false c2L4.high (highExtra c2L4.pairs) c2L4.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c2L4S3_ok :
    checkAt tarOf 2 3 1690 true c2L4S3 [] (1777498565804682540719467519 / 18690048000000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c2L4S4_ok :
    checkAt tarOf 2 4 1690 true c2L4S4 [] (11887269962505521 / 125000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c2L5H_ok :
    checkAt tarOf 2 7 1690 false c2L5.high (highExtra c2L5.pairs) c2L5.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c2L5S3_ok :
    checkAt tarOf 2 3 1704 true c2L5S3 [] (2089367444065004866799647831 / 21200486400000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c2L5S4_ok :
    checkAt tarOf 2 4 1704 true c2L5S4 [] (543644954186121957678929 / 5520960000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c2L6H_ok :
    checkAt tarOf 2 7 1704 false c2L6.high (highExtra c2L6.pairs) c2L6.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c2L6S3_ok :
    checkAt tarOf 2 3 1725 true c2L6S3 [] (87133806509111043159290671 / 858470400000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c2L6S4_ok :
    checkAt tarOf 2 4 1725 true c2L6S4 [] (1740060975957265606466575579 / 17169408000000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c2L7H_ok :
    checkAt tarOf 2 7 1725 false c2L7.high (highExtra c2L7.pairs) c2L7.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c2L7S3_ok :
    checkAt tarOf 2 3 1764 true c2L7S3 [] (3840881293874988883510043 / 37632000000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c2L7S4_ok :
    checkAt tarOf 2 4 1764 true c2L7S4 [] (2983104242470077670350181103 / 29262643200000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem caseD2_ok : checkCase tarOf 2 caseD2 certRate = true :=
  checkCase_of (startOK_of_three (r2 := c2R2) (r3 := c2R3) (r4 := c2R4) (by decide) rfl (by decide)
      C2R2g1653_ok C2R2g1764_ok C2R3_ok C2R4_ok)
    (checkLinks_cons
      (linkOK_of_two (l := c2L0) (r3 := c2L0S3) (r4 := c2L0S4) (L3 := (203032203070205330650362461 / 2214936576000000000000000000 : ℚ)) (L4 := (22839389905766780345812620113 / 249180364800000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c2L0H_ok c2L0S3_ok c2L0S4_ok
        (by decide +kernel) (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_two (l := c2L1) (r3 := c2L1S3) (r4 := c2L1S4) (L3 := (719988753650481 / 7812500000000000 : ℚ)) (L4 := (5115326091412656158373745121 / 55506124800000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c2L1H_ok c2L1S3_ok c2L1S4_ok
        (by decide +kernel) (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_two (l := c2L2) (r3 := c2L2S3) (r4 := c2L2S4) (L3 := (90612444600029581145372747 / 978609600000000000000000000 : ℚ)) (L4 := (604160514076692235134804697 / 6524064000000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c2L2H_ok c2L2S3_ok c2L2S4_ok
        (by decide +kernel) (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_two (l := c2L3) (r3 := c2L3S3) (r4 := c2L3S4) (L3 := (16140100929572645663732753 / 172441600000000000000000000 : ℚ)) (L4 := (2017294868158297625224677 / 21555200000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c2L3H_ok c2L3S3_ok c2L3S4_ok
        (by decide +kernel) (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_two (l := c2L4) (r3 := c2L4S3) (r4 := c2L4S4) (L3 := (1777498565804682540719467519 / 18690048000000000000000000000 : ℚ)) (L4 := (11887269962505521 / 125000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c2L4H_ok c2L4S3_ok c2L4S4_ok
        (by decide +kernel) (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_two (l := c2L5) (r3 := c2L5S3) (r4 := c2L5S4) (L3 := (2089367444065004866799647831 / 21200486400000000000000000000 : ℚ)) (L4 := (543644954186121957678929 / 5520960000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c2L5H_ok c2L5S3_ok c2L5S4_ok
        (by decide +kernel) (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_two (l := c2L6) (r3 := c2L6S3) (r4 := c2L6S4) (L3 := (87133806509111043159290671 / 858470400000000000000000000 : ℚ)) (L4 := (1740060975957265606466575579 / 17169408000000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c2L6H_ok c2L6S3_ok c2L6S4_ok
        (by decide +kernel) (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_two (l := c2L7) (r3 := c2L7S3) (r4 := c2L7S4) (L3 := (3840881293874988883510043 / 37632000000000000000000000 : ℚ)) (L4 := (2983104242470077670350181103 / 29262643200000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c2L7H_ok c2L7S3_ok c2L7S4_ok
        (by decide +kernel) (by decide +kernel))
      checkLinks_nil))))))))

end Selector

-- Kernel checks of shift case 4: each `checkAt` by `decide +kernel` through `checkAt_of_fast`,
-- the link inequalities by `decide +kernel`, combined into `caseD4_ok`.
import Submission.Selector.PriceFast
import Submission.Selector.PriceData.Rate
import Submission.Selector.PriceData.TarOf
import Submission.Selector.PriceData.Rows.C4

namespace Selector

theorem C4R2g1653_ok :
    checkAt tarOf 4 2 1653 false c4R2 [] certRate = true :=
  checkAt_of_fast (by decide +kernel)

theorem C4R2g1764_ok :
    checkAt tarOf 4 2 1764 false c4R2 [] certRate = true :=
  checkAt_of_fast (by decide +kernel)

theorem C4R3_ok :
    checkAt tarOf 4 3 1666 false c4R3 [] certRate = true :=
  checkAt_of_fast (by decide +kernel)

theorem C4R4_ok :
    checkAt tarOf 4 4 1666 false c4R4 [] certRate = true :=
  checkAt_of_fast (by decide +kernel)

theorem c4L0H_ok :
    checkAt tarOf 4 7 1666 false c4L0.high (highExtra c4L0.pairs) c4L0.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c4L0S3_ok :
    checkAt tarOf 4 3 1673 true c4L0S3 [] (140617489975298330939197 / 1505700000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c4L0S4_ok :
    checkAt tarOf 4 4 1673 true c4L0S4 [] (1373590221987074961995447483 / 14867712000000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c4L1H_ok :
    checkAt tarOf 4 7 1673 false c4L1.high (highExtra c4L1.pairs) c4L1.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c4L1S3_ok :
    checkAt tarOf 4 3 1679 true c4L1S3 [] (62944330216764179422159 / 671600000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c4L1S4_ok :
    checkAt tarOf 4 4 1679 true c4L1S4 [] (242137761834174193367551721 / 2611180800000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c4L2H_ok :
    checkAt tarOf 4 7 1679 false c4L2.high (highExtra c4L2.pairs) c4L2.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c4L2S3_ok :
    checkAt tarOf 4 3 1686 true c4L2S3 [] (1475042998047037 / 15625000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c4L2S4_ok :
    checkAt tarOf 4 4 1686 true c4L2S4 [] (72608479387497974855791259 / 776908800000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c4L3H_ok :
    checkAt tarOf 4 7 1686 false c4L3.high (highExtra c4L3.pairs) c4L3.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c4L3S3_ok :
    checkAt tarOf 4 3 1700 true c4L3S3 [] (973384188931356115402104863 / 10152345600000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c4L3S4_ok :
    checkAt tarOf 4 4 1700 true c4L3S4 [] (1653402140203028199619 / 17408000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c4L4H_ok :
    checkAt tarOf 4 7 1700 false c4L4.high (highExtra c4L4.pairs) c4L4.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c4L4S3_ok :
    checkAt tarOf 4 3 1725 true c4L4S3 [] (7622045357034703824887647 / 74649600000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c4L4S4_ok :
    checkAt tarOf 4 4 1725 true c4L4S4 [] (258410049364618915722532057 / 2543616000000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c4L5H_ok :
    checkAt tarOf 4 7 1725 false c4L5.high (highExtra c4L5.pairs) c4L5.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c4L5S3_ok :
    checkAt tarOf 4 3 1764 true c4L5S3 [] (4156051467923611860348361 / 40642560000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c4L5S4_ok :
    checkAt tarOf 4 4 1764 true c4L5S4 [] (2980733127281963750677861103 / 29262643200000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem caseD4_ok : checkCase tarOf 4 caseD4 certRate = true :=
  checkCase_of (startOK_of_three (r2 := c4R2) (r3 := c4R3) (r4 := c4R4) (by decide) rfl (by decide)
      C4R2g1653_ok C4R2g1764_ok C4R3_ok C4R4_ok)
    (checkLinks_cons
      (linkOK_of_two (l := c4L0) (r3 := c4L0S3) (r4 := c4L0S4) (L3 := (140617489975298330939197 / 1505700000000000000000000 : ℚ)) (L4 := (1373590221987074961995447483 / 14867712000000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c4L0H_ok c4L0S3_ok c4L0S4_ok
        (by decide +kernel) (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_two (l := c4L1) (r3 := c4L1S3) (r4 := c4L1S4) (L3 := (62944330216764179422159 / 671600000000000000000000 : ℚ)) (L4 := (242137761834174193367551721 / 2611180800000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c4L1H_ok c4L1S3_ok c4L1S4_ok
        (by decide +kernel) (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_two (l := c4L2) (r3 := c4L2S3) (r4 := c4L2S4) (L3 := (1475042998047037 / 15625000000000000 : ℚ)) (L4 := (72608479387497974855791259 / 776908800000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c4L2H_ok c4L2S3_ok c4L2S4_ok
        (by decide +kernel) (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_two (l := c4L3) (r3 := c4L3S3) (r4 := c4L3S4) (L3 := (973384188931356115402104863 / 10152345600000000000000000000 : ℚ)) (L4 := (1653402140203028199619 / 17408000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c4L3H_ok c4L3S3_ok c4L3S4_ok
        (by decide +kernel) (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_two (l := c4L4) (r3 := c4L4S3) (r4 := c4L4S4) (L3 := (7622045357034703824887647 / 74649600000000000000000000 : ℚ)) (L4 := (258410049364618915722532057 / 2543616000000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c4L4H_ok c4L4S3_ok c4L4S4_ok
        (by decide +kernel) (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_two (l := c4L5) (r3 := c4L5S3) (r4 := c4L5S4) (L3 := (4156051467923611860348361 / 40642560000000000000000000 : ℚ)) (L4 := (2980733127281963750677861103 / 29262643200000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c4L5H_ok c4L5S3_ok c4L5S4_ok
        (by decide +kernel) (by decide +kernel))
      checkLinks_nil))))))

end Selector

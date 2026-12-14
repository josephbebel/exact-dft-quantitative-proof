-- Kernel checks of shift case 1: each `checkAt` by `decide +kernel` through `checkAt_of_fast`,
-- the link inequalities by `decide +kernel`, combined into `caseD1_ok`.
import Submission.Selector.PriceFast
import Submission.Selector.PriceData.Rate
import Submission.Selector.PriceData.TarOf
import Submission.Selector.PriceData.Rows.C1

namespace Selector

theorem C1R2g1653_ok :
    checkAt tarOf 1 2 1653 false c1R2 [] certRate = true :=
  checkAt_of_fast (by decide +kernel)

theorem C1R2g1764_ok :
    checkAt tarOf 1 2 1764 false c1R2 [] certRate = true :=
  checkAt_of_fast (by decide +kernel)

theorem C1R3_ok :
    checkAt tarOf 1 3 1666 false c1R3 [] certRate = true :=
  checkAt_of_fast (by decide +kernel)

theorem C1R4_ok :
    checkAt tarOf 1 4 1666 false c1R4 [] certRate = true :=
  checkAt_of_fast (by decide +kernel)

theorem c1L0H_ok :
    checkAt tarOf 1 7 1666 false c1L0.high (highExtra c1L0.pairs) c1L0.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c1L0S3_ok :
    checkAt tarOf 1 3 1670 true c1L0S3 [] (1903690255393358879019953413 / 20777472000000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c1L0S4_ok :
    checkAt tarOf 1 4 1670 true c1L0S4 [] (391675304769655854395649 / 4275200000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c1L1H_ok :
    checkAt tarOf 1 7 1670 false c1L1.high (highExtra c1L1.pairs) c1L1.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c1L1S3_ok :
    checkAt tarOf 1 3 1674 true c1L1S3 [] (7104403540396872229941923 / 77137920000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c1L1S4_ok :
    checkAt tarOf 1 4 1674 true c1L1S4 [] (295997479356701785461223 / 3214080000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c1L2H_ok :
    checkAt tarOf 1 7 1674 false c1L2.high (highExtra c1L2.pairs) c1L2.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c1L2S3_ok :
    checkAt tarOf 1 3 1678 true c1L2S3 [] (522613241542997952583387 / 5663250000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c1L2S4_ok :
    checkAt tarOf 1 4 1678 true c1L2S4 [] (317105042404198981860375639 / 3436544000000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c1L3H_ok :
    checkAt tarOf 1 7 1678 false c1L3.high (highExtra c1L3.pairs) c1L3.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c1L3S3_ok :
    checkAt tarOf 1 3 1684 true c1L3S3 [] (15271566145215890466852463 / 163684800000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c1L3S4_ok :
    checkAt tarOf 1 4 1684 true c1L3S4 [] (12065435277775171209510109 / 129331200000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c1L4H_ok :
    checkAt tarOf 1 7 1684 false c1L4.high (highExtra c1L4.pairs) c1L4.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c1L4S3_ok :
    checkAt tarOf 1 3 1695 true c1L4S3 [] (83943294651867644480153291 / 878688000000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c1L4S4_ok :
    checkAt tarOf 1 4 1695 true c1L4S4 [] (119376050443959045195996593 / 1249689600000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c1L5H_ok :
    checkAt tarOf 1 7 1695 false c1L5.high (highExtra c1L5.pairs) c1L5.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c1L5S3_ok :
    checkAt tarOf 1 3 1710 true c1L5S3 [] (34767408318265380288303157 / 354585600000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c1L5S4_ok :
    checkAt tarOf 1 4 1710 true c1L5S4 [] (678993562324847826474109 / 6925500000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c1L6H_ok :
    checkAt tarOf 1 7 1710 false c1L6.high (highExtra c1L6.pairs) c1L6.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c1L6S3_ok :
    checkAt tarOf 1 3 1730 true c1L6S3 [] (7000726165543792502481 / 69200000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c1L6S4_ok :
    checkAt tarOf 1 4 1730 true c1L6S4 [] (108869644862669183185834979 / 1076198400000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c1L7H_ok :
    checkAt tarOf 1 7 1730 false c1L7.high (highExtra c1L7.pairs) c1L7.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c1L7S3_ok :
    checkAt tarOf 1 3 1764 true c1L7S3 [] (3828177397666694381110043 / 37632000000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c1L7S4_ok :
    checkAt tarOf 1 4 1764 true c1L7S4 [] (232554493066406308791444613 / 2286144000000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem caseD1_ok : checkCase tarOf 1 caseD1 certRate = true :=
  checkCase_of (startOK_of_three (r2 := c1R2) (r3 := c1R3) (r4 := c1R4) (by decide) rfl (by decide)
      C1R2g1653_ok C1R2g1764_ok C1R3_ok C1R4_ok)
    (checkLinks_cons
      (linkOK_of_two (l := c1L0) (r3 := c1L0S3) (r4 := c1L0S4) (L3 := (1903690255393358879019953413 / 20777472000000000000000000000 : ℚ)) (L4 := (391675304769655854395649 / 4275200000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c1L0H_ok c1L0S3_ok c1L0S4_ok
        (by decide +kernel) (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_two (l := c1L1) (r3 := c1L1S3) (r4 := c1L1S4) (L3 := (7104403540396872229941923 / 77137920000000000000000000 : ℚ)) (L4 := (295997479356701785461223 / 3214080000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c1L1H_ok c1L1S3_ok c1L1S4_ok
        (by decide +kernel) (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_two (l := c1L2) (r3 := c1L2S3) (r4 := c1L2S4) (L3 := (522613241542997952583387 / 5663250000000000000000000 : ℚ)) (L4 := (317105042404198981860375639 / 3436544000000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c1L2H_ok c1L2S3_ok c1L2S4_ok
        (by decide +kernel) (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_two (l := c1L3) (r3 := c1L3S3) (r4 := c1L3S4) (L3 := (15271566145215890466852463 / 163684800000000000000000000 : ℚ)) (L4 := (12065435277775171209510109 / 129331200000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c1L3H_ok c1L3S3_ok c1L3S4_ok
        (by decide +kernel) (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_two (l := c1L4) (r3 := c1L4S3) (r4 := c1L4S4) (L3 := (83943294651867644480153291 / 878688000000000000000000000 : ℚ)) (L4 := (119376050443959045195996593 / 1249689600000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c1L4H_ok c1L4S3_ok c1L4S4_ok
        (by decide +kernel) (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_two (l := c1L5) (r3 := c1L5S3) (r4 := c1L5S4) (L3 := (34767408318265380288303157 / 354585600000000000000000000 : ℚ)) (L4 := (678993562324847826474109 / 6925500000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c1L5H_ok c1L5S3_ok c1L5S4_ok
        (by decide +kernel) (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_two (l := c1L6) (r3 := c1L6S3) (r4 := c1L6S4) (L3 := (7000726165543792502481 / 69200000000000000000000 : ℚ)) (L4 := (108869644862669183185834979 / 1076198400000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c1L6H_ok c1L6S3_ok c1L6S4_ok
        (by decide +kernel) (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_two (l := c1L7) (r3 := c1L7S3) (r4 := c1L7S4) (L3 := (3828177397666694381110043 / 37632000000000000000000000 : ℚ)) (L4 := (232554493066406308791444613 / 2286144000000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c1L7H_ok c1L7S3_ok c1L7S4_ok
        (by decide +kernel) (by decide +kernel))
      checkLinks_nil))))))))

end Selector

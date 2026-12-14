-- Kernel checks of shift case 7: each `checkAt` by `decide +kernel` through `checkAt_of_fast`,
-- the link inequalities by `decide +kernel`, combined into `caseD7_ok`.
import Submission.Selector.PriceFast
import Submission.Selector.PriceData.Rate
import Submission.Selector.PriceData.TarOf
import Submission.Selector.PriceData.Rows.C7

namespace Selector

theorem C7R4_ok :
    checkAt tarOf 7 4 1659 false c7R4 [] certRate = true :=
  checkAt_of_fast (by decide +kernel)

theorem c7L0H_ok :
    checkAt tarOf 7 7 1659 false c7L0.high (highExtra c7L0.pairs) c7L0.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c7L0S4_ok :
    checkAt tarOf 7 4 1664 true c7L0S4 [] (324716958218345875002981 / 3328000000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c7L1H_ok :
    checkAt tarOf 7 7 1664 false c7L1.high (highExtra c7L1.pairs) c7L1.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c7L1S4_ok :
    checkAt tarOf 7 4 1670 true c7L1S4 [] (51093800747961505701992047 / 519436800000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c7L2H_ok :
    checkAt tarOf 7 7 1670 false c7L2.high (highExtra c7L2.pairs) c7L2.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c7L2S4_ok :
    checkAt tarOf 7 4 1680 true c7L2S4 [] (24877416673353967 / 250000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c7L3H_ok :
    checkAt tarOf 7 7 1680 false c7L3.high (highExtra c7L3.pairs) c7L3.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c7L3S4_ok :
    checkAt tarOf 7 4 1690 true c7L3S4 [] (34832765491139584340630237 / 346112000000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c7L4H_ok :
    checkAt tarOf 7 7 1690 false c7L4.high (highExtra c7L4.pairs) c7L4.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c7L4S4_ok :
    checkAt tarOf 7 4 1720 true c7L4S4 [] (31354151967293787129473531 / 297216000000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c7L5H_ok :
    checkAt tarOf 7 7 1720 false c7L5.high (highExtra c7L5.pairs) c7L5.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c7L5S4_ok :
    checkAt tarOf 7 4 1764 true c7L5S4 [] (11927642876767604535796489 / 112896000000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem caseD7_ok : checkCase tarOf 7 caseD7 certRate = true :=
  checkCase_of (startOK_of_one (r4 := c7R4) (by decide) rfl (by decide) C7R4_ok)
    (checkLinks_cons
      (linkOK_of_one (l := c7L0) (r4 := c7L0S4) (L4 := (324716958218345875002981 / 3328000000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c7L0H_ok c7L0S4_ok (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_one (l := c7L1) (r4 := c7L1S4) (L4 := (51093800747961505701992047 / 519436800000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c7L1H_ok c7L1S4_ok (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_one (l := c7L2) (r4 := c7L2S4) (L4 := (24877416673353967 / 250000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c7L2H_ok c7L2S4_ok (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_one (l := c7L3) (r4 := c7L3S4) (L4 := (34832765491139584340630237 / 346112000000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c7L3H_ok c7L3S4_ok (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_one (l := c7L4) (r4 := c7L4S4) (L4 := (31354151967293787129473531 / 297216000000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c7L4H_ok c7L4S4_ok (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_one (l := c7L5) (r4 := c7L5S4) (L4 := (11927642876767604535796489 / 112896000000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c7L5H_ok c7L5S4_ok (by decide +kernel))
      checkLinks_nil))))))

end Selector

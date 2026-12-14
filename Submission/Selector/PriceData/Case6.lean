-- Kernel checks of shift case 6: each `checkAt` by `decide +kernel` through `checkAt_of_fast`,
-- the link inequalities by `decide +kernel`, combined into `caseD6_ok`.
import Submission.Selector.PriceFast
import Submission.Selector.PriceData.Rate
import Submission.Selector.PriceData.TarOf
import Submission.Selector.PriceData.Rows.C6

namespace Selector

theorem C6R4_ok :
    checkAt tarOf 6 4 1707 false c6R4 [] certRate = true :=
  checkAt_of_fast (by decide +kernel)

theorem c6L0H_ok :
    checkAt tarOf 6 7 1707 false c6L0.high (highExtra c6L0.pairs) c6L0.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c6L0S4_ok :
    checkAt tarOf 6 4 1764 true c6L0S4 [] (16972027767149288473768057 / 174182400000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem caseD6_ok : checkCase tarOf 6 caseD6 certRate = true :=
  checkCase_of (startOK_of_one (r4 := c6R4) (by decide) rfl (by decide) C6R4_ok)
    (checkLinks_cons
      (linkOK_of_one (l := c6L0) (r4 := c6L0S4) (L4 := (16972027767149288473768057 / 174182400000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c6L0H_ok c6L0S4_ok (by decide +kernel))
      checkLinks_nil)

end Selector

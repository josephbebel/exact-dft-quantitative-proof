-- Kernel checks of shift case 0: each `checkAt` by `decide +kernel` through `checkAt_of_fast`,
-- the link inequalities by `decide +kernel`, combined into `caseD0_ok`.
import Submission.Selector.PriceFast
import Submission.Selector.PriceData.Rate
import Submission.Selector.PriceData.TarOf
import Submission.Selector.PriceData.Rows.C0

namespace Selector

theorem C0R2g1653_ok :
    checkAt tarOf 0 2 1653 false c0R2 [] certRate = true :=
  checkAt_of_fast (by decide +kernel)

theorem C0R2g1764_ok :
    checkAt tarOf 0 2 1764 false c0R2 [] certRate = true :=
  checkAt_of_fast (by decide +kernel)

theorem C0R3_ok :
    checkAt tarOf 0 3 1695 false c0R3 [] certRate = true :=
  checkAt_of_fast (by decide +kernel)

theorem C0R4_ok :
    checkAt tarOf 0 4 1695 false c0R4 [] certRate = true :=
  checkAt_of_fast (by decide +kernel)

theorem c0L0H_ok :
    checkAt tarOf 0 7 1695 false c0L0.high (highExtra c0L0.pairs) c0L0.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c0L0S3_ok :
    checkAt tarOf 0 3 1730 true c0L0S3 [] (531729410057249502720491 / 5668864000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c0L0S4_ok :
    checkAt tarOf 0 4 1730 true c0L0S4 [] (484539497914508881319659067 / 5165752320000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c0L1H_ok :
    checkAt tarOf 0 7 1730 false c0L1.high (highExtra c0L1.pairs) c0L1.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c0L1S3_ok :
    checkAt tarOf 0 3 1764 true c0L1S3 [] (137857188060057245117141477 / 1393459200000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c0L1S4_ok :
    checkAt tarOf 0 4 1764 true c0L1S4 [] (17870488789323609479422549 / 180633600000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem caseD0_ok : checkCase tarOf 0 caseD0 certRate = true :=
  checkCase_of (startOK_of_three (r2 := c0R2) (r3 := c0R3) (r4 := c0R4) (by decide) rfl (by decide)
      C0R2g1653_ok C0R2g1764_ok C0R3_ok C0R4_ok)
    (checkLinks_cons
      (linkOK_of_two (l := c0L0) (r3 := c0L0S3) (r4 := c0L0S4) (L3 := (531729410057249502720491 / 5668864000000000000000000 : ℚ)) (L4 := (484539497914508881319659067 / 5165752320000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c0L0H_ok c0L0S3_ok c0L0S4_ok
        (by decide +kernel) (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_two (l := c0L1) (r3 := c0L1S3) (r4 := c0L1S4) (L3 := (137857188060057245117141477 / 1393459200000000000000000000 : ℚ)) (L4 := (17870488789323609479422549 / 180633600000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c0L1H_ok c0L1S3_ok c0L1S4_ok
        (by decide +kernel) (by decide +kernel))
      checkLinks_nil))

end Selector

-- Kernel checks of shift case 5: each `checkAt` by `decide +kernel` through `checkAt_of_fast`,
-- the link inequalities by `decide +kernel`, combined into `caseD5_ok`.
import Submission.Selector.PriceFast
import Submission.Selector.PriceData.Rate
import Submission.Selector.PriceData.TarOf
import Submission.Selector.PriceData.Rows.C5

namespace Selector

theorem C5R4_ok :
    checkAt tarOf 5 4 1653 false c5R4 [] certRate = true :=
  checkAt_of_fast (by decide +kernel)

theorem c5L0H_ok :
    checkAt tarOf 5 7 1653 false c5L0.high (highExtra c5L0.pairs) c5L0.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c5L0S4_ok :
    checkAt tarOf 5 4 1655 true c5L0S4 [] (1046545647286654392870119 / 10846208000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c5L1H_ok :
    checkAt tarOf 5 7 1655 false c5L1.high (highExtra c5L1.pairs) c5L1.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c5L1S4_ok :
    checkAt tarOf 5 4 1657 true c5L1S4 [] (240347904191737509446705121503 / 2473887744000000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c5L2H_ok :
    checkAt tarOf 5 7 1657 false c5L2.high (highExtra c5L2.pairs) c5L2.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c5L2S4_ok :
    checkAt tarOf 5 4 1660 true c5L2S4 [] (830967806222062921167199 / 8499200000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c5L3H_ok :
    checkAt tarOf 5 7 1660 false c5L3.high (highExtra c5L3.pairs) c5L3.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c5L3S4_ok :
    checkAt tarOf 5 4 1663 true c5L3S4 [] (12204400334528466193718205383 / 124142284800000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c5L4H_ok :
    checkAt tarOf 5 7 1663 false c5L4.high (highExtra c5L4.pairs) c5L4.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c5L4S4_ok :
    checkAt tarOf 5 4 1668 true c5L4S4 [] (129496537713292554118583309 / 1297036800000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c5L5H_ok :
    checkAt tarOf 5 7 1668 false c5L5.high (highExtra c5L5.pairs) c5L5.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c5L5S4_ok :
    checkAt tarOf 5 4 1674 true c5L5S4 [] (1888595150549031192577684499 / 18513100800000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c5L6H_ok :
    checkAt tarOf 5 7 1674 false c5L6.high (highExtra c5L6.pairs) c5L6.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c5L6S4_ok :
    checkAt tarOf 5 4 1684 true c5L6S4 [] (5571905046263422571613 / 53888000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c5L7H_ok :
    checkAt tarOf 5 7 1684 false c5L7.high (highExtra c5L7.pairs) c5L7.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c5L7S4_ok :
    checkAt tarOf 5 4 1695 true c5L7S4 [] (226093154851298935372667 / 2169600000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c5L8H_ok :
    checkAt tarOf 5 7 1695 false c5L8.high (highExtra c5L8.pairs) c5L8.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c5L8S4_ok :
    checkAt tarOf 5 4 1715 true c5L8S4 [] (733525699690573151400527 / 6945750000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c5L9H_ok :
    checkAt tarOf 5 7 1715 false c5L9.high (highExtra c5L9.pairs) c5L9.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c5L9S4_ok :
    checkAt tarOf 5 4 1740 true c5L9S4 [] (1016428925515625065847803211 / 9621504000000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c5L10H_ok :
    checkAt tarOf 5 7 1740 false c5L10.high (highExtra c5L10.pairs) c5L10.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c5L10S4_ok :
    checkAt tarOf 5 4 1764 true c5L10S4 [] (2332103735105261512794197 / 22579200000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem caseD5_ok : checkCase tarOf 5 caseD5 certRate = true :=
  checkCase_of (startOK_of_one (r4 := c5R4) (by decide) rfl (by decide) C5R4_ok)
    (checkLinks_cons
      (linkOK_of_one (l := c5L0) (r4 := c5L0S4) (L4 := (1046545647286654392870119 / 10846208000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c5L0H_ok c5L0S4_ok (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_one (l := c5L1) (r4 := c5L1S4) (L4 := (240347904191737509446705121503 / 2473887744000000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c5L1H_ok c5L1S4_ok (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_one (l := c5L2) (r4 := c5L2S4) (L4 := (830967806222062921167199 / 8499200000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c5L2H_ok c5L2S4_ok (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_one (l := c5L3) (r4 := c5L3S4) (L4 := (12204400334528466193718205383 / 124142284800000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c5L3H_ok c5L3S4_ok (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_one (l := c5L4) (r4 := c5L4S4) (L4 := (129496537713292554118583309 / 1297036800000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c5L4H_ok c5L4S4_ok (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_one (l := c5L5) (r4 := c5L5S4) (L4 := (1888595150549031192577684499 / 18513100800000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c5L5H_ok c5L5S4_ok (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_one (l := c5L6) (r4 := c5L6S4) (L4 := (5571905046263422571613 / 53888000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c5L6H_ok c5L6S4_ok (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_one (l := c5L7) (r4 := c5L7S4) (L4 := (226093154851298935372667 / 2169600000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c5L7H_ok c5L7S4_ok (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_one (l := c5L8) (r4 := c5L8S4) (L4 := (733525699690573151400527 / 6945750000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c5L8H_ok c5L8S4_ok (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_one (l := c5L9) (r4 := c5L9S4) (L4 := (1016428925515625065847803211 / 9621504000000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c5L9H_ok c5L9S4_ok (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_one (l := c5L10) (r4 := c5L10S4) (L4 := (2332103735105261512794197 / 22579200000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c5L10H_ok c5L10S4_ok (by decide +kernel))
      checkLinks_nil)))))))))))

end Selector

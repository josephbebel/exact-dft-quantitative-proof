-- Kernel checks of shift case 3: each `checkAt` by `decide +kernel` through `checkAt_of_fast`,
-- the link inequalities by `decide +kernel`, combined into `caseD3_ok`.
import Submission.Selector.PriceFast
import Submission.Selector.PriceData.Rate
import Submission.Selector.PriceData.TarOf
import Submission.Selector.PriceData.Rows.C3

namespace Selector

theorem C3R2g1653_ok :
    checkAt tarOf 3 2 1653 false c3R2 [] certRate = true :=
  checkAt_of_fast (by decide +kernel)

theorem C3R2g1764_ok :
    checkAt tarOf 3 2 1764 false c3R2 [] certRate = true :=
  checkAt_of_fast (by decide +kernel)

theorem C3R3_ok :
    checkAt tarOf 3 3 1664 false c3R3 [] certRate = true :=
  checkAt_of_fast (by decide +kernel)

theorem C3R4_ok :
    checkAt tarOf 3 4 1664 false c3R4 [] certRate = true :=
  checkAt_of_fast (by decide +kernel)

theorem c3L0H_ok :
    checkAt tarOf 3 7 1664 false c3L0.high (highExtra c3L0.pairs) c3L0.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c3L0S3_ok :
    checkAt tarOf 3 3 1670 true c3L0S3 [] (12277058221318296122489 / 133600000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c3L0S4_ok :
    checkAt tarOf 3 4 1670 true c3L0S4 [] (9165175073170781905224054913 / 99731865600000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c3L1H_ok :
    checkAt tarOf 3 7 1670 false c3L1.high (highExtra c3L1.pairs) c3L1.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c3L1S3_ok :
    checkAt tarOf 3 3 1675 true c3L1S3 [] (463143930551827226152366387 / 5001523200000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c3L1S4_ok :
    checkAt tarOf 3 4 1675 true c3L1S4 [] (79418558483265956427599 / 857600000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c3L2H_ok :
    checkAt tarOf 3 7 1675 false c3L2.high (highExtra c3L2.pairs) c3L2.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c3L2S3_ok :
    checkAt tarOf 3 3 1680 true c3L2S3 [] (1935186296946885780615526747 / 20901888000000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c3L2S4_ok :
    checkAt tarOf 3 4 1680 true c3L2S4 [] (96762282633563435423337977 / 1045094400000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c3L3H_ok :
    checkAt tarOf 3 7 1680 false c3L3.high (highExtra c3L3.pairs) c3L3.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c3L3S3_ok :
    checkAt tarOf 3 3 1690 true c3L3S3 [] (47824766428465541247489805553 / 504631296000000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c3L3S4_ok :
    checkAt tarOf 3 4 1690 true c3L3S4 [] (1640245495532215922992079 / 17305600000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c3L4H_ok :
    checkAt tarOf 3 7 1690 false c3L4.high (highExtra c3L4.pairs) c3L4.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c3L4S3_ok :
    checkAt tarOf 3 3 1700 true c3L4S3 [] (55955532061845875100391 / 587520000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c3L4S4_ok :
    checkAt tarOf 3 4 1700 true c3L4S4 [] (4835057473132180224984041341 / 50761728000000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c3L5H_ok :
    checkAt tarOf 3 7 1700 false c3L5.high (highExtra c3L5.pairs) c3L5.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c3L5S3_ok :
    checkAt tarOf 3 3 1719 true c3L5S3 [] (7186114880876205747652359877 / 71290368000000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c3L5S4_ok :
    checkAt tarOf 3 4 1719 true c3L5S4 [] (1754562841938327052915129 / 17404875000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c3L6H_ok :
    checkAt tarOf 3 7 1719 false c3L6.high (highExtra c3L6.pairs) c3L6.hval = true :=
  checkAt_of_fast (by decide +kernel)

theorem c3L6S3_ok :
    checkAt tarOf 3 3 1764 true c3L6S3 [] (121914272707898961972991 / 1190700000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem c3L6S4_ok :
    checkAt tarOf 3 4 1764 true c3L6S4 [] (14981982408388817866257382891 / 146313216000000000000000000000 : ℚ) = true :=
  checkAt_of_fast (by decide +kernel)

theorem caseD3_ok : checkCase tarOf 3 caseD3 certRate = true :=
  checkCase_of (startOK_of_three (r2 := c3R2) (r3 := c3R3) (r4 := c3R4) (by decide) rfl (by decide)
      C3R2g1653_ok C3R2g1764_ok C3R3_ok C3R4_ok)
    (checkLinks_cons
      (linkOK_of_two (l := c3L0) (r3 := c3L0S3) (r4 := c3L0S4) (L3 := (12277058221318296122489 / 133600000000000000000000 : ℚ)) (L4 := (9165175073170781905224054913 / 99731865600000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c3L0H_ok c3L0S3_ok c3L0S4_ok
        (by decide +kernel) (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_two (l := c3L1) (r3 := c3L1S3) (r4 := c3L1S4) (L3 := (463143930551827226152366387 / 5001523200000000000000000000 : ℚ)) (L4 := (79418558483265956427599 / 857600000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c3L1H_ok c3L1S3_ok c3L1S4_ok
        (by decide +kernel) (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_two (l := c3L2) (r3 := c3L2S3) (r4 := c3L2S4) (L3 := (1935186296946885780615526747 / 20901888000000000000000000000 : ℚ)) (L4 := (96762282633563435423337977 / 1045094400000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c3L2H_ok c3L2S3_ok c3L2S4_ok
        (by decide +kernel) (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_two (l := c3L3) (r3 := c3L3S3) (r4 := c3L3S4) (L3 := (47824766428465541247489805553 / 504631296000000000000000000000 : ℚ)) (L4 := (1640245495532215922992079 / 17305600000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c3L3H_ok c3L3S3_ok c3L3S4_ok
        (by decide +kernel) (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_two (l := c3L4) (r3 := c3L4S3) (r4 := c3L4S4) (L3 := (55955532061845875100391 / 587520000000000000000000 : ℚ)) (L4 := (4835057473132180224984041341 / 50761728000000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c3L4H_ok c3L4S3_ok c3L4S4_ok
        (by decide +kernel) (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_two (l := c3L5) (r3 := c3L5S3) (r4 := c3L5S4) (L3 := (7186114880876205747652359877 / 71290368000000000000000000000 : ℚ)) (L4 := (1754562841938327052915129 / 17404875000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c3L5H_ok c3L5S3_ok c3L5S4_ok
        (by decide +kernel) (by decide +kernel))
      (checkLinks_cons
      (linkOK_of_two (l := c3L6) (r3 := c3L6S3) (r4 := c3L6S4) (L3 := (121914272707898961972991 / 1190700000000000000000000 : ℚ)) (L4 := (14981982408388817866257382891 / 146313216000000000000000000000 : ℚ))
        (by decide) rfl rfl (by decide +kernel) c3L6H_ok c3L6S3_ok c3L6S4_ok
        (by decide +kernel) (by decide +kernel))
      checkLinks_nil)))))))

end Selector

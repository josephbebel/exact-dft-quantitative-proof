-- Kernel checks of the common rows (sectors 5 and 6 at `γ = 1.653, 1.764`, sector 7 at
-- `γ = 1.764`): each `checkAt` by `decide +kernel` through `checkAt_of_fast`, combined into
-- `common_ok`.
import Submission.Selector.PriceFast
import Submission.Selector.PriceData.Rate
import Submission.Selector.PriceData.TarOf
import Submission.Selector.PriceData.Rows.Common

namespace Selector

theorem Com5g1653_ok :
    checkAt tarOf 5 5 1653 false commonRow5 [] certRate = true :=
  checkAt_of_fast (by decide +kernel)

theorem Com5g1764_ok :
    checkAt tarOf 5 5 1764 false commonRow5 [] certRate = true :=
  checkAt_of_fast (by decide +kernel)

theorem Com6g1653_ok :
    checkAt tarOf 5 6 1653 false commonRow6 [] certRate = true :=
  checkAt_of_fast (by decide +kernel)

theorem Com6g1764_ok :
    checkAt tarOf 5 6 1764 false commonRow6 [] certRate = true :=
  checkAt_of_fast (by decide +kernel)

theorem Com7g1764_ok :
    checkAt tarOf 0 7 1764 false commonRow7 [] certRate = true :=
  checkAt_of_fast (by decide +kernel)

theorem common_ok : checkCommon tarOf commonRow5 commonRow6 commonRow7 certRate = true :=
  checkCommon_of (by decide +kernel) (by decide +kernel) (by decide +kernel)
    Com5g1653_ok Com5g1764_ok Com6g1653_ok Com6g1764_ok Com7g1764_ok

end Selector

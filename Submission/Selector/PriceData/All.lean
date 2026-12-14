-- Price-certificate data: the tariff tables `tarOf` (`Tariff/`, `TarOf.lean`), the rows and link
-- data of the shift cases `caseD0`–`caseD7` (`Rows/`), the common rows, and the rate `certRate`.
-- Every tariff knot and every row is a separate `decide +kernel` check, run on the evaluators of
-- `PriceFast` and transferred by `checkTariffAt_of_fast` (via `tariff_eq_fast`) and
-- `checkAt_of_fast` (via `fastRow_sound`). `PriceSharedFinal` combines the checks.
import Submission.Selector.PriceData.Case0
import Submission.Selector.PriceData.Case1
import Submission.Selector.PriceData.Case2
import Submission.Selector.PriceData.Case3
import Submission.Selector.PriceData.Case4
import Submission.Selector.PriceData.Case5
import Submission.Selector.PriceData.Case6
import Submission.Selector.PriceData.Case7
import Submission.Selector.PriceData.Common

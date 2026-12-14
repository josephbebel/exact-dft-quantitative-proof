-- The tariff lookup `tarOf` over the 33 multipliers `certGammas`; `tarOf_ok` and `tarOf_cases`
-- turn the kernel checks `tarNNNN_ok` into `TariffTable` statements (`tariffTable_of_check`).
import Submission.Selector.PriceData.Tariff.T1653
import Submission.Selector.PriceData.Tariff.T1655
import Submission.Selector.PriceData.Tariff.T1657
import Submission.Selector.PriceData.Tariff.T1659
import Submission.Selector.PriceData.Tariff.T1660
import Submission.Selector.PriceData.Tariff.T1663
import Submission.Selector.PriceData.Tariff.T1664
import Submission.Selector.PriceData.Tariff.T1665
import Submission.Selector.PriceData.Tariff.T1666
import Submission.Selector.PriceData.Tariff.T1668
import Submission.Selector.PriceData.Tariff.T1669
import Submission.Selector.PriceData.Tariff.T1670
import Submission.Selector.PriceData.Tariff.T1673
import Submission.Selector.PriceData.Tariff.T1674
import Submission.Selector.PriceData.Tariff.T1675
import Submission.Selector.PriceData.Tariff.T1678
import Submission.Selector.PriceData.Tariff.T1679
import Submission.Selector.PriceData.Tariff.T1680
import Submission.Selector.PriceData.Tariff.T1684
import Submission.Selector.PriceData.Tariff.T1686
import Submission.Selector.PriceData.Tariff.T1690
import Submission.Selector.PriceData.Tariff.T1695
import Submission.Selector.PriceData.Tariff.T1700
import Submission.Selector.PriceData.Tariff.T1704
import Submission.Selector.PriceData.Tariff.T1707
import Submission.Selector.PriceData.Tariff.T1710
import Submission.Selector.PriceData.Tariff.T1715
import Submission.Selector.PriceData.Tariff.T1719
import Submission.Selector.PriceData.Tariff.T1720
import Submission.Selector.PriceData.Tariff.T1725
import Submission.Selector.PriceData.Tariff.T1730
import Submission.Selector.PriceData.Tariff.T1740
import Submission.Selector.PriceData.Tariff.T1764

namespace Selector

/-- The certified tariff table of each multiplier used by the certificate. -/
def tarOf : ℕ → List ℚ
  | 1653 => tar1653
  | 1655 => tar1655
  | 1657 => tar1657
  | 1659 => tar1659
  | 1660 => tar1660
  | 1663 => tar1663
  | 1664 => tar1664
  | 1665 => tar1665
  | 1666 => tar1666
  | 1668 => tar1668
  | 1669 => tar1669
  | 1670 => tar1670
  | 1673 => tar1673
  | 1674 => tar1674
  | 1675 => tar1675
  | 1678 => tar1678
  | 1679 => tar1679
  | 1680 => tar1680
  | 1684 => tar1684
  | 1686 => tar1686
  | 1690 => tar1690
  | 1695 => tar1695
  | 1700 => tar1700
  | 1704 => tar1704
  | 1707 => tar1707
  | 1710 => tar1710
  | 1715 => tar1715
  | 1719 => tar1719
  | 1720 => tar1720
  | 1725 => tar1725
  | 1730 => tar1730
  | 1740 => tar1740
  | 1764 => tar1764
  | _ => []

/-- The multipliers of the certificate (units `10⁻³`). -/
def certGammas : List ℕ := [1653, 1655, 1657, 1659, 1660, 1663, 1664, 1665, 1666, 1668, 1669, 1670, 1673, 1674, 1675, 1678, 1679, 1680, 1684, 1686, 1690, 1695, 1700, 1704, 1707, 1710, 1715, 1719, 1720, 1725, 1730, 1740, 1764]

theorem tarOf_ok : ∀ g ∈ certGammas, TariffTable ((g : ℚ) / 1000) (tarOf g) := by
  intro g hg
  simp only [certGammas, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [tarOf] using tariffTable_of_check tar1653_ok
  · simpa [tarOf] using tariffTable_of_check tar1655_ok
  · simpa [tarOf] using tariffTable_of_check tar1657_ok
  · simpa [tarOf] using tariffTable_of_check tar1659_ok
  · simpa [tarOf] using tariffTable_of_check tar1660_ok
  · simpa [tarOf] using tariffTable_of_check tar1663_ok
  · simpa [tarOf] using tariffTable_of_check tar1664_ok
  · simpa [tarOf] using tariffTable_of_check tar1665_ok
  · simpa [tarOf] using tariffTable_of_check tar1666_ok
  · simpa [tarOf] using tariffTable_of_check tar1668_ok
  · simpa [tarOf] using tariffTable_of_check tar1669_ok
  · simpa [tarOf] using tariffTable_of_check tar1670_ok
  · simpa [tarOf] using tariffTable_of_check tar1673_ok
  · simpa [tarOf] using tariffTable_of_check tar1674_ok
  · simpa [tarOf] using tariffTable_of_check tar1675_ok
  · simpa [tarOf] using tariffTable_of_check tar1678_ok
  · simpa [tarOf] using tariffTable_of_check tar1679_ok
  · simpa [tarOf] using tariffTable_of_check tar1680_ok
  · simpa [tarOf] using tariffTable_of_check tar1684_ok
  · simpa [tarOf] using tariffTable_of_check tar1686_ok
  · simpa [tarOf] using tariffTable_of_check tar1690_ok
  · simpa [tarOf] using tariffTable_of_check tar1695_ok
  · simpa [tarOf] using tariffTable_of_check tar1700_ok
  · simpa [tarOf] using tariffTable_of_check tar1704_ok
  · simpa [tarOf] using tariffTable_of_check tar1707_ok
  · simpa [tarOf] using tariffTable_of_check tar1710_ok
  · simpa [tarOf] using tariffTable_of_check tar1715_ok
  · simpa [tarOf] using tariffTable_of_check tar1719_ok
  · simpa [tarOf] using tariffTable_of_check tar1720_ok
  · simpa [tarOf] using tariffTable_of_check tar1725_ok
  · simpa [tarOf] using tariffTable_of_check tar1730_ok
  · simpa [tarOf] using tariffTable_of_check tar1740_ok
  · simpa [tarOf] using tariffTable_of_check tar1764_ok

/-- Every lookup is either empty or a certified table. -/
theorem tarOf_cases (g : ℕ) : tarOf g = [] ∨ TariffTable ((g : ℚ) / 1000) (tarOf g) := by
  unfold tarOf
  split
  · exact Or.inr (by simpa using tariffTable_of_check tar1653_ok)
  · exact Or.inr (by simpa using tariffTable_of_check tar1655_ok)
  · exact Or.inr (by simpa using tariffTable_of_check tar1657_ok)
  · exact Or.inr (by simpa using tariffTable_of_check tar1659_ok)
  · exact Or.inr (by simpa using tariffTable_of_check tar1660_ok)
  · exact Or.inr (by simpa using tariffTable_of_check tar1663_ok)
  · exact Or.inr (by simpa using tariffTable_of_check tar1664_ok)
  · exact Or.inr (by simpa using tariffTable_of_check tar1665_ok)
  · exact Or.inr (by simpa using tariffTable_of_check tar1666_ok)
  · exact Or.inr (by simpa using tariffTable_of_check tar1668_ok)
  · exact Or.inr (by simpa using tariffTable_of_check tar1669_ok)
  · exact Or.inr (by simpa using tariffTable_of_check tar1670_ok)
  · exact Or.inr (by simpa using tariffTable_of_check tar1673_ok)
  · exact Or.inr (by simpa using tariffTable_of_check tar1674_ok)
  · exact Or.inr (by simpa using tariffTable_of_check tar1675_ok)
  · exact Or.inr (by simpa using tariffTable_of_check tar1678_ok)
  · exact Or.inr (by simpa using tariffTable_of_check tar1679_ok)
  · exact Or.inr (by simpa using tariffTable_of_check tar1680_ok)
  · exact Or.inr (by simpa using tariffTable_of_check tar1684_ok)
  · exact Or.inr (by simpa using tariffTable_of_check tar1686_ok)
  · exact Or.inr (by simpa using tariffTable_of_check tar1690_ok)
  · exact Or.inr (by simpa using tariffTable_of_check tar1695_ok)
  · exact Or.inr (by simpa using tariffTable_of_check tar1700_ok)
  · exact Or.inr (by simpa using tariffTable_of_check tar1704_ok)
  · exact Or.inr (by simpa using tariffTable_of_check tar1707_ok)
  · exact Or.inr (by simpa using tariffTable_of_check tar1710_ok)
  · exact Or.inr (by simpa using tariffTable_of_check tar1715_ok)
  · exact Or.inr (by simpa using tariffTable_of_check tar1719_ok)
  · exact Or.inr (by simpa using tariffTable_of_check tar1720_ok)
  · exact Or.inr (by simpa using tariffTable_of_check tar1725_ok)
  · exact Or.inr (by simpa using tariffTable_of_check tar1730_ok)
  · exact Or.inr (by simpa using tariffTable_of_check tar1740_ok)
  · exact Or.inr (by simpa using tariffTable_of_check tar1764_ok)
  · exact Or.inl rfl

end Selector

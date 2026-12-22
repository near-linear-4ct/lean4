import ReverseStar
import AdjProbeRows13
namespace DFlat.Cartwheel.Cover
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable def orders832_1697 : Rules.Star.Rows := [[9, 10, 16, 17, 15, 14, 20], [5, 6, 7, 20, 13, 15, 18], [2, 3, 18, 14, 13, 17], [10, 11, 12, 21, 19, 17, 13], [2, 15, 13, 16, 19], [3, 4, 5, 14, 15], [1, 2, 17, 16, 21], [7, 8, 9, 13, 14], [0, 1, 19, 16, 12]]
theorem checkedRing832_1697 : ReverseStar.ringCheck adjRow832 orders832_1697 = true := by decide +kernel
noncomputable def orders833_1698 : Rules.Star.Rows := [[3, 4, 15, 16, 17], [8, 9, 10, 19, 18, 17, 16], [4, 5, 6, 16, 13], [6, 7, 8, 14, 17, 13, 15], [2, 3, 13, 16, 14, 18], [2, 17, 14, 19, 20], [10, 11, 12, 21, 20, 18, 14], [1, 2, 18, 19, 21], [0, 1, 20, 19, 12]]
theorem checkedRing833_1698 : ReverseStar.ringCheck adjRow833 orders833_1698 = true := by decide +kernel
noncomputable def orders834_1699 : Rules.Star.Rows := [[1, 2, 18, 16, 21], [4, 5, 6, 15, 19, 17, 20], [6, 7, 8, 19, 14], [10, 11, 12, 21, 13, 18, 17], [9, 10, 16, 18, 20, 14, 19], [2, 20, 17, 16, 13], [8, 9, 17, 14, 15], [2, 3, 4, 14, 17, 18], [0, 1, 13, 16, 12]]
theorem checkedRing834_1699 : ReverseStar.ringCheck adjRow834 orders834_1699 = true := by decide +kernel
noncomputable def orders835_1700 : Rules.Star.Rows := [[7, 8, 9, 14, 20], [9, 10, 17, 15, 19, 20, 13], [2, 19, 14, 17, 16], [1, 2, 15, 17, 21], [10, 11, 12, 21, 16, 15, 14], [4, 5, 6, 20, 19], [2, 3, 4, 18, 20, 14, 15], [6, 7, 13, 14, 19, 18], [0, 1, 16, 17, 12]]
theorem checkedRing835_1700 : ReverseStar.ringCheck adjRow835 orders835_1700 = true := by decide +kernel
noncomputable def orders836_1701 : Rules.Star.Rows := [[8, 9, 17, 21, 16, 15, 19], [5, 6, 7, 18, 20], [1, 2, 3, 20, 19, 13, 16], [0, 1, 15, 13, 21, 12], [9, 10, 11, 21, 13], [7, 8, 19, 20, 14], [8, 13, 15, 20, 18], [3, 4, 5, 14, 18, 19, 15], [11, 12, 16, 13, 17]]
theorem checkedRing836_1701 : ReverseStar.ringCheck adjRow836 orders836_1701 = true := by decide +kernel
noncomputable def orders837_1702 : Rules.Star.Rows := [[8, 9, 10, 17, 18, 20, 19], [4, 5, 6, 15, 20], [6, 7, 19, 20, 14], [0, 1, 18, 17, 12], [10, 11, 12, 16, 18, 13], [1, 2, 21, 20, 13, 17, 16], [7, 8, 13, 20, 15], [4, 14, 15, 19, 13, 18, 21], [2, 3, 4, 20, 18]]
theorem checkedRing837_1702 : ReverseStar.ringCheck adjRow837 orders837_1702 = true := by decide +kernel
noncomputable def orders838_1703 : Rules.Star.Rows := [[6, 7, 20, 15, 14], [5, 6, 13, 15, 16], [2, 3, 16, 14, 13, 20, 18], [3, 4, 5, 14, 15], [9, 10, 11, 19, 18, 20], [1, 2, 15, 20, 17, 19, 21], [11, 12, 21, 18, 17], [7, 8, 9, 17, 18, 15, 13], [0, 1, 18, 19, 12]]
theorem checkedRing838_1703 : ReverseStar.ringCheck adjRow838 orders838_1703 = true := by decide +kernel
noncomputable def orders839_1704 : Rules.Star.Rows := [[7, 8, 9, 15, 14], [5, 6, 7, 13, 15, 19, 16], [9, 10, 19, 14, 13], [3, 4, 5, 14, 19, 17, 18], [11, 12, 21, 20, 18, 16, 19], [2, 3, 16, 17, 20], [10, 11, 17, 16, 14, 15], [1, 2, 18, 17, 21], [0, 1, 20, 17, 12]]
theorem checkedRing839_1704 : ReverseStar.ringCheck adjRow839 orders839_1704 = true := by decide +kernel
noncomputable def orders840_1705 : Rules.Star.Rows := [[9, 10, 11, 20, 14], [8, 9, 13, 20, 19, 18, 16], [4, 5, 6, 17, 18], [7, 8, 14, 18, 17], [6, 7, 16, 18, 15], [3, 4, 15, 17, 16, 14, 19], [1, 2, 3, 18, 14, 20, 21], [11, 12, 21, 19, 14, 13], [0, 1, 19, 20, 12]]
theorem checkedRing840_1705 : ReverseStar.ringCheck adjRow840 orders840_1705 = true := by decide +kernel
noncomputable def orders841_1706 : Rules.Star.Rows := [[9, 10, 15, 14, 16], [6, 7, 16, 13, 15, 17, 18], [10, 11, 17, 14, 13], [7, 8, 9, 13, 14], [11, 12, 21, 20, 18, 14, 15], [5, 6, 14, 17, 20, 19], [3, 4, 5, 18, 20], [1, 2, 3, 19, 18, 17, 21], [0, 1, 20, 17, 12]]
theorem checkedRing841_1706 : ReverseStar.ringCheck adjRow841 orders841_1706 = true := by decide +kernel
noncomputable def orders842_1707 : Rules.Star.Rows := [[9, 10, 18, 15, 14], [8, 9, 13, 15, 16], [5, 6, 16, 14, 13, 18, 17], [6, 7, 8, 14, 15], [3, 4, 5, 15, 18, 20], [10, 11, 19, 20, 17, 15, 13], [11, 12, 21, 20, 18], [1, 2, 3, 17, 18, 19, 21], [0, 1, 20, 19, 12]]
theorem checkedRing842_1707 : ReverseStar.ringCheck adjRow842 orders842_1707 = true := by decide +kernel
noncomputable def orders843_1708 : Rules.Star.Rows := [[8, 9, 15, 20, 19], [3, 4, 20, 15, 17], [9, 10, 16, 17, 14, 20, 13], [10, 11, 12, 21, 18, 17, 15], [2, 3, 14, 15, 16, 18], [1, 2, 17, 16, 21], [6, 7, 8, 13, 20], [4, 5, 6, 19, 13, 15, 14], [0, 1, 18, 16, 12]]
theorem checkedRing843_1708 : ReverseStar.ringCheck adjRow843 orders843_1708 = true := by decide +kernel
noncomputable def orders844_1709 : Rules.Star.Rows := [[8, 9, 16, 17, 19, 15, 14], [7, 8, 13, 15, 18], [3, 4, 5, 18, 14, 13, 19], [9, 10, 11, 17, 13], [11, 12, 21, 20, 19, 13, 16], [5, 6, 7, 14, 15], [2, 3, 15, 13, 17, 20], [1, 2, 19, 17, 21], [0, 1, 20, 17, 12]]
theorem checkedRing844_1709 : ReverseStar.ringCheck adjRow844 orders844_1709 = true := by decide +kernel
noncomputable def orders845_1710 : Rules.Star.Rows := [[6, 7, 20, 19, 17], [2, 3, 4, 17, 16], [0, 1, 21, 18, 12], [2, 14, 17, 19, 18, 21], [4, 5, 6, 13, 19, 16, 14], [10, 11, 12, 15, 21, 16, 19], [9, 10, 18, 16, 17, 13, 20], [7, 8, 9, 19, 13], [1, 2, 16, 18, 15]]
theorem checkedRing845_1710 : ReverseStar.ringCheck adjRow845 orders845_1710 = true := by decide +kernel
noncomputable def orders846_1711 : Rules.Star.Rows := [[10, 11, 12, 21, 18, 14, 19], [2, 3, 4, 15, 19, 13, 18], [4, 5, 16, 17, 20, 19, 14], [5, 6, 7, 17, 15], [7, 8, 20, 15, 16], [1, 2, 14, 13, 21], [10, 13, 14, 15, 20], [8, 9, 10, 19, 15, 17], [0, 1, 18, 13, 12]]
theorem checkedRing846_1711 : ReverseStar.ringCheck adjRow846 orders846_1711 = true := by decide +kernel
noncomputable def orders847_1712 : Rules.Star.Rows := [[8, 9, 10, 16, 14], [7, 8, 13, 16, 15], [5, 6, 7, 14, 16, 17, 19], [10, 11, 12, 17, 15, 14, 13], [12, 21, 20, 18, 19, 15, 16], [2, 3, 4, 19, 17, 20], [4, 5, 15, 17, 18], [1, 2, 18, 17, 21], [0, 1, 20, 17, 12]]
theorem checkedRing847_1712 : ReverseStar.ringCheck adjRow847 orders847_1712 = true := by decide +kernel
noncomputable def orders848_1713 : Rules.Star.Rows := [[5, 6, 7, 20, 19], [4, 5, 19, 18, 21], [8, 9, 10, 17, 19, 20], [0, 1, 18, 17, 12], [10, 11, 12, 16, 18, 19, 15], [1, 2, 21, 14, 19, 17, 16], [5, 13, 20, 15, 17, 18, 14], [7, 8, 15, 19, 13], [2, 3, 4, 14, 18]]
theorem checkedRing848_1713 : ReverseStar.ringCheck adjRow848 orders848_1713 = true := by decide +kernel
noncomputable def orders849_1714 : Rules.Star.Rows := [[6, 7, 8, 14, 15], [8, 9, 10, 16, 17, 15, 13], [5, 6, 13, 14, 17], [10, 11, 19, 17, 14], [4, 5, 15, 14, 16, 19, 18], [2, 3, 4, 17, 19, 20], [11, 12, 21, 20, 18, 17, 16], [1, 2, 18, 19, 21], [0, 1, 20, 19, 12]]
theorem checkedRing849_1714 : ReverseStar.ringCheck adjRow849 orders849_1714 = true := by decide +kernel
noncomputable def orders850_1715 : Rules.Star.Rows := [[7, 8, 9, 15, 21, 17, 14], [6, 7, 13, 17, 19, 16], [9, 10, 11, 21, 13], [4, 5, 6, 14, 19], [12, 20, 18, 19, 14, 13, 21], [1, 2, 19, 17, 20], [2, 3, 4, 16, 14, 17, 18], [0, 1, 18, 17, 12], [11, 12, 17, 13, 15]]
theorem checkedRing850_1715 : ReverseStar.ringCheck adjRow850 orders850_1715 = true := by decide +kernel
noncomputable def orders851_1716 : Rules.Star.Rows := [[6, 7, 16, 17, 15], [11, 12, 20, 21, 17, 16, 18], [4, 5, 6, 13, 17], [7, 8, 9, 18, 14, 17, 13], [4, 15, 13, 16, 14, 21, 19], [9, 10, 11, 14, 16], [2, 3, 4, 17, 21], [0, 1, 21, 14, 12], [1, 2, 19, 17, 14, 20]]
theorem checkedRing851_1716 : ReverseStar.ringCheck adjRow851 orders851_1716 = true := by decide +kernel
noncomputable def orders852_1717 : Rules.Star.Rows := [[6, 7, 8, 19, 20, 15, 14], [5, 6, 13, 15, 16], [1, 2, 3, 16, 14, 13, 20], [3, 4, 5, 14, 15], [10, 11, 12, 21, 20, 18], [9, 10, 17, 20, 19], [8, 9, 18, 20, 13], [1, 15, 13, 19, 18, 17, 21], [0, 1, 20, 17, 12]]
theorem checkedRing852_1717 : ReverseStar.ringCheck adjRow852 orders852_1717 = true := by decide +kernel
noncomputable def orders853_1718 : Rules.Star.Rows := [[1, 16, 14, 15, 18, 17, 21], [3, 4, 19, 20, 15, 13, 16], [7, 8, 9, 18, 13, 14, 20], [1, 2, 3, 14, 13], [10, 11, 12, 21, 13, 18], [9, 10, 17, 13, 15], [4, 5, 6, 20, 14], [6, 7, 15, 14, 19], [0, 1, 13, 17, 12]]
theorem checkedRing853_1718 : ReverseStar.ringCheck adjRow853 orders853_1718 = true := by decide +kernel
noncomputable def orders854_1719 : Rules.Star.Rows := [[10, 11, 18, 15, 14], [8, 9, 10, 13, 15], [8, 14, 13, 18, 19, 16, 17], [4, 5, 6, 17, 15, 19], [6, 7, 8, 15, 16], [11, 12, 21, 20, 19, 15, 13], [2, 3, 4, 16, 15, 18, 20], [1, 2, 19, 18, 21], [0, 1, 20, 18, 12]]
theorem checkedRing854_1719 : ReverseStar.ringCheck adjRow854 orders854_1719 = true := by decide +kernel
noncomputable def orders855_1720 : Rules.Star.Rows := [[3, 4, 14, 15, 19], [4, 5, 6, 16, 20, 15, 13], [9, 17, 18, 19, 13, 14, 20], [6, 7, 8, 20, 14], [9, 10, 11, 18, 15], [11, 12, 21, 19, 15, 17], [1, 2, 3, 13, 15, 18, 21], [8, 9, 15, 14, 16], [0, 1, 19, 18, 12]]
theorem checkedRing855_1720 : ReverseStar.ringCheck adjRow855 orders855_1720 = true := by decide +kernel
noncomputable def orders856_1721 : Rules.Star.Rows := [[9, 10, 11, 14, 15], [11, 12, 17, 15, 13], [8, 9, 13, 14, 17, 16, 18], [4, 5, 6, 18, 15, 17, 20], [12, 21, 19, 20, 16, 15, 14], [6, 7, 8, 15, 16], [1, 2, 3, 20, 17, 21], [3, 4, 16, 17, 19], [0, 1, 19, 17, 12]]
theorem checkedRing856_1721 : ReverseStar.ringCheck adjRow856 orders856_1721 = true := by decide +kernel
noncomputable def orders857_1722 : Rules.Star.Rows := [[8, 9, 10, 15, 19], [2, 3, 20, 19, 16], [10, 11, 12, 21, 16, 19, 13], [1, 2, 14, 19, 15, 21], [7, 8, 19, 20, 18], [5, 6, 7, 17, 20], [8, 13, 15, 16, 14, 20, 17], [3, 4, 5, 18, 17, 19, 14], [0, 1, 16, 15, 12]]
theorem checkedRing857_1722 : ReverseStar.ringCheck adjRow857 orders857_1722 = true := by decide +kernel
noncomputable def orders858_1723 : Rules.Star.Rows := [[2, 16, 14, 20, 19, 17, 18], [5, 6, 7, 20, 13, 16, 15], [3, 4, 5, 14, 16], [2, 3, 15, 14, 13], [10, 11, 12, 21, 18, 13, 19], [1, 2, 13, 17, 21], [8, 9, 10, 17, 13, 20], [7, 8, 19, 13, 14], [0, 1, 18, 17, 12]]
theorem checkedRing858_1723 : ReverseStar.ringCheck adjRow858 orders858_1723 = true := by decide +kernel
noncomputable def orders859_1724 : Rules.Star.Rows := [[2, 3, 4, 19, 13, 15, 14], [6, 7, 20, 17, 15, 12, 19], [1, 2, 12, 15, 16, 18, 21], [12, 13, 17, 16, 14], [9, 18, 14, 15, 17], [9, 16, 15, 13, 20], [9, 10, 11, 21, 14, 16], [4, 5, 6, 13, 12], [7, 8, 9, 17, 13], [0, 1, 14, 18, 11]]
theorem checkedRing859_1724 : ReverseStar.ringCheck adjRow859 orders859_1724 = true := by decide +kernel
noncomputable def orders860_1725 : Rules.Star.Rows := [[10, 13, 15, 21, 20], [8, 15, 12, 10, 9], [4, 17, 19, 21, 15, 6, 5], [6, 14, 21, 12, 13, 8, 7], [1, 18, 19, 17, 3, 2], [3, 16, 19, 14, 4], [0, 11, 19, 16, 1], [11, 20, 21, 14, 17, 16, 18], [10, 12, 21, 19, 11], [12, 15, 14, 19, 20]]
theorem checkedRing860_1725 : ReverseStar.ringCheck adjRow860 orders860_1725 = true := by decide +kernel
noncomputable def orders861_1726 : Rules.Star.Rows := [[7, 14, 16, 20, 13, 18, 15], [1, 2, 3, 19, 18, 12, 20], [7, 8, 9, 16, 12], [5, 6, 7, 12, 18, 17], [9, 10, 11, 21, 20, 12, 14], [4, 5, 15, 18, 19], [12, 13, 19, 17, 15], [3, 4, 17, 18, 13], [1, 13, 12, 16, 21], [0, 1, 20, 16, 11]]
theorem checkedRing861_1726 : ReverseStar.ringCheck adjRow861 orders861_1726 = true := by decide +kernel
noncomputable def orders862_1727 : Rules.Star.Rows := [[5, 14, 19, 18, 16], [9, 10, 20, 21, 15], [5, 6, 7, 15, 21, 19, 12], [7, 8, 9, 13, 21, 14], [3, 4, 5, 12, 18], [0, 1, 18, 19, 11], [1, 2, 3, 16, 12, 19, 17], [11, 17, 18, 12, 14, 21, 20], [10, 11, 19, 21, 13], [13, 20, 19, 14, 15]]
theorem checkedRing862_1727 : ReverseStar.ringCheck adjRow862 orders862_1727 = true := by decide +kernel
noncomputable def orders863_1728 : Rules.Star.Rows := [[4, 5, 6, 14, 15, 16, 18], [7, 8, 17, 15, 14], [6, 7, 13, 15, 12], [12, 14, 13, 17, 16], [1, 2, 18, 12, 15, 17, 20], [8, 9, 19, 20, 16, 15, 13], [2, 3, 4, 12, 16], [9, 10, 11, 21, 20, 17], [1, 16, 17, 19, 21], [0, 1, 20, 19, 11]]
theorem checkedRing863_1728 : ReverseStar.ringCheck adjRow863 orders863_1728 = true := by decide +kernel
noncomputable def orders864_1729 : Rules.Star.Rows := [[8, 9, 16, 18, 15, 13, 14], [4, 5, 20, 14, 12, 15, 17], [8, 12, 13, 20, 19], [12, 18, 21, 17, 13], [9, 10, 11, 18, 12], [2, 3, 4, 13, 15, 21], [0, 1, 21, 15, 12, 16, 11], [6, 7, 8, 14, 20], [5, 6, 19, 14, 13], [1, 2, 17, 15, 18]]
theorem checkedRing864_1729 : ReverseStar.ringCheck adjRow864 orders864_1729 = true := by decide +kernel
noncomputable def orders865_1730 : Rules.Star.Rows := [[5, 6, 7, 14, 16], [1, 2, 3, 15, 17], [7, 8, 18, 16, 12], [3, 4, 16, 18, 20, 17, 13], [4, 5, 12, 14, 18, 15], [0, 1, 13, 15, 20, 19, 11], [8, 9, 21, 20, 15, 16, 14], [10, 11, 17, 20, 21], [15, 18, 21, 19, 17], [9, 10, 19, 20, 18]]
theorem checkedRing865_1730 : ReverseStar.ringCheck adjRow865 orders865_1730 = true := by decide +kernel
noncomputable def orders866_1731 : Rules.Star.Rows := [[9, 10, 11, 21, 18], [4, 5, 6, 20, 16], [15, 16, 18, 21, 17], [3, 4, 16, 14, 17], [4, 13, 20, 19, 18, 14, 15], [1, 2, 3, 15, 14, 21], [8, 9, 12, 21, 14, 16, 19], [7, 8, 18, 16, 20], [6, 7, 19, 16, 13], [0, 1, 17, 14, 18, 12, 11]]
theorem checkedRing866_1731 : ReverseStar.ringCheck adjRow866 orders866_1731 = true := by decide +kernel
noncomputable def orders867_1732 : Rules.Star.Rows := [[14, 15, 16, 18, 20], [3, 4, 14, 21, 19], [4, 15, 12, 20, 21, 13], [4, 5, 16, 12, 14], [5, 6, 18, 12, 15], [8, 9, 10, 20, 18], [6, 7, 8, 17, 20, 12, 16], [1, 2, 3, 13, 21], [10, 11, 21, 14, 12, 18, 17], [0, 1, 19, 13, 14, 20, 11]]
theorem checkedRing867_1732 : ReverseStar.ringCheck adjRow867 orders867_1732 = true := by decide +kernel
noncomputable def orders868_1733 : Rules.Star.Rows := [[8, 9, 10, 20, 16, 15], [1, 2, 3, 17, 18], [4, 5, 6, 16, 17], [6, 7, 8, 12, 16], [6, 15, 12, 20, 19, 17, 14], [3, 4, 14, 16, 19, 18, 13], [0, 1, 13, 17, 19, 21, 11], [16, 20, 21, 18, 17], [10, 21, 19, 16, 12], [10, 11, 18, 19, 20]]
theorem checkedRing868_1733 : ReverseStar.ringCheck adjRow868 orders868_1733 = true := by decide +kernel
noncomputable def orders869_1734 : Rules.Star.Rows := [[8, 9, 10, 15, 16], [5, 6, 7, 16, 17], [10, 22, 21, 18, 19, 16, 13], [7, 8, 13, 15, 19, 17, 14], [3, 4, 5, 14, 16, 19], [1, 2, 3, 19, 15, 21, 20], [3, 17, 16, 15, 18], [0, 1, 18, 21, 12], [12, 20, 18, 15, 22], [10, 11, 12, 21, 15]]
theorem checkedRing869_1734 : ReverseStar.ringCheck adjRow869 orders869_1734 = true := by decide +kernel
noncomputable def orders870_1735 : Rules.Star.Rows := [[4, 5, 14, 22, 21, 19, 20], [5, 6, 16, 15, 17, 22, 13], [8, 9, 10, 18, 17, 14, 16], [6, 7, 8, 15, 14], [12, 22, 14, 15, 18], [10, 11, 12, 17, 15], [1, 2, 20, 13, 21], [2, 3, 4, 13, 19], [0, 1, 19, 13, 22, 12], [12, 21, 13, 14, 17]]
theorem checkedRing870_1735 : ReverseStar.ringCheck adjRow870 orders870_1735 = true := by decide +kernel
noncomputable def orders871_1736 : Rules.Star.Rows := [[7, 8, 18, 15, 14], [7, 13, 15, 16, 17], [10, 11, 19, 16, 14, 13, 18], [4, 5, 17, 14, 15, 19, 21], [5, 6, 7, 14, 16], [8, 9, 10, 15, 13], [11, 12, 22, 20, 21, 16, 15], [1, 2, 3, 21, 19, 22], [3, 4, 16, 19, 20], [0, 1, 20, 19, 12]]
theorem checkedRing871_1736 : ReverseStar.ringCheck adjRow871 orders871_1736 = true := by decide +kernel
noncomputable def orders872_1737 : Rules.Star.Rows := [[1, 21, 16, 14, 22], [10, 11, 12, 22, 13, 16, 17], [3, 4, 5, 19, 20], [8, 17, 14, 13, 21, 20, 18], [8, 9, 10, 14, 16], [7, 8, 16, 20, 19], [5, 6, 7, 18, 20, 15], [2, 3, 15, 19, 18, 16, 21], [1, 2, 20, 16, 13], [0, 1, 13, 14, 12]]
theorem checkedRing872_1737 : ReverseStar.ringCheck adjRow872 orders872_1737 = true := by decide +kernel
noncomputable def orders873_1738 : Rules.Star.Rows := [[10, 11, 12, 19, 15, 14, 17], [2, 21, 20, 16, 17, 13, 15], [1, 2, 14, 13, 19], [5, 6, 18, 17, 14, 20], [8, 9, 10, 13, 14, 16, 18], [6, 7, 8, 17, 16], [0, 1, 15, 13, 12], [5, 16, 14, 21, 22], [2, 3, 22, 20, 14], [3, 4, 5, 20, 21]]
theorem checkedRing873_1738 : ReverseStar.ringCheck adjRow873 orders873_1738 = true := by decide +kernel
noncomputable def orders874_1739 : Rules.Star.Rows := [[10, 11, 14, 17, 19, 15, 16], [11, 20, 21, 17, 13], [6, 7, 8, 16, 13, 19], [8, 9, 10, 13, 15], [3, 4, 18, 19, 13, 14, 21], [4, 5, 6, 19, 17], [6, 15, 13, 17, 18], [11, 12, 22, 21, 14], [1, 2, 3, 17, 14, 20, 22], [0, 1, 21, 20, 12]]
theorem checkedRing874_1739 : ReverseStar.ringCheck adjRow874 orders874_1739 = true := by decide +kernel
noncomputable def orders875_1740 : Rules.Star.Rows := [[9, 10, 20, 14, 16], [2, 19, 15, 16, 13, 20, 21], [4, 17, 16, 14, 19], [8, 9, 13, 14, 15, 17, 18], [4, 5, 6, 18, 16, 15], [6, 7, 8, 16, 17], [2, 3, 4, 15, 14], [10, 11, 12, 22, 21, 14, 13], [1, 2, 14, 20, 22], [0, 1, 21, 20, 12]]
theorem checkedRing875_1740 : ReverseStar.ringCheck adjRow875 orders875_1740 = true := by decide +kernel
noncomputable def orders876_1741 : Rules.Star.Rows := [[8, 9, 10, 14, 19], [10, 15, 18, 19, 13], [10, 11, 12, 22, 16, 18, 14], [1, 2, 18, 15, 22], [6, 7, 8, 19, 20], [2, 3, 21, 19, 14, 15, 16], [8, 13, 14, 18, 21, 20, 17], [4, 5, 6, 17, 19, 21], [3, 4, 20, 19, 18], [0, 1, 16, 15, 12]]
theorem checkedRing876_1741 : ReverseStar.ringCheck adjRow876 orders876_1741 = true := by decide +kernel
noncomputable def orders877_1742 : Rules.Star.Rows := [[3, 14, 19, 18, 15, 17, 16], [1, 19, 13, 3, 2], [7, 17, 13, 18, 8], [3, 13, 17, 5, 4], [5, 16, 13, 15, 7, 6], [8, 15, 13, 19, 22, 20, 9], [0, 12, 22, 18, 13, 14, 1], [9, 18, 22, 21, 10], [10, 20, 22, 12, 11], [12, 21, 20, 18, 19]]
theorem checkedRing877_1742 : ReverseStar.ringCheck adjRow877 orders877_1742 = true := by decide +kernel
noncomputable def orders878_1743 : Rules.Star.Rows := [[9, 10, 11, 14, 20, 16, 15], [11, 12, 22, 20, 13], [9, 13, 16, 17, 21], [2, 3, 18, 17, 15, 13, 20], [6, 7, 21, 15, 16, 18, 19], [3, 4, 19, 17, 16], [4, 5, 6, 17, 18], [1, 2, 16, 13, 14, 22], [7, 8, 9, 15, 17], [0, 1, 20, 14, 12]]
theorem checkedRing878_1743 : ReverseStar.ringCheck adjRow878 orders878_1743 = true := by decide +kernel
noncomputable def orders879_1744 : Rules.Star.Rows := [[7, 8, 9, 17, 21], [2, 3, 15, 20, 21, 16], [3, 4, 19, 20, 14], [1, 2, 14, 21, 17, 18, 22], [9, 10, 11, 18, 16, 21, 13], [11, 12, 22, 16, 17], [4, 5, 6, 20, 15], [6, 21, 14, 15, 19], [6, 7, 13, 17, 16, 14, 20], [0, 1, 16, 18, 12]]
theorem checkedRing879_1744 : ReverseStar.ringCheck adjRow879 orders879_1744 = true := by decide +kernel
noncomputable def orders880_1745 : Rules.Star.Rows := [[8, 9, 10, 14, 16], [10, 15, 19, 16, 13], [10, 11, 17, 20, 21, 19, 14], [6, 7, 8, 13, 14, 19, 18], [11, 12, 22, 20, 15], [4, 5, 6, 16, 19], [3, 4, 18, 16, 14, 15, 21], [1, 2, 21, 15, 17, 22], [2, 3, 19, 15, 20], [0, 1, 20, 17, 12]]
theorem checkedRing880_1745 : ReverseStar.ringCheck adjRow880 orders880_1745 = true := by decide +kernel
noncomputable def orders881_1746 : Rules.Star.Rows := [[4, 5, 6, 18, 21, 15], [1, 21, 20, 16, 19], [3, 4, 13, 21, 22], [10, 11, 12, 19, 14, 20, 17], [8, 9, 10, 16, 20], [6, 7, 20, 21, 13], [0, 1, 14, 16, 12], [7, 8, 17, 16, 14, 21, 18], [1, 22, 15, 13, 18, 20, 14], [1, 2, 3, 15, 21]]
theorem checkedRing881_1746 : ReverseStar.ringCheck adjRow881 orders881_1746 = true := by decide +kernel
noncomputable def orders882_1747 : Rules.Star.Rows := [[4, 15, 16, 18, 17], [5, 17, 18, 7, 6], [2, 21, 19, 16, 13, 4, 3], [10, 20, 18, 13, 15, 19, 11], [4, 13, 18, 14, 5], [7, 14, 17, 13, 16, 20, 8], [11, 16, 15, 21, 22, 12], [8, 18, 16, 10, 9], [1, 22, 19, 15, 2], [0, 12, 19, 21, 1]]
theorem checkedRing882_1747 : ReverseStar.ringCheck adjRow882 orders882_1747 = true := by decide +kernel
noncomputable def orders883_1748 : Rules.Star.Rows := [[8, 9, 15, 14, 21], [5, 6, 21, 13, 15, 16], [9, 10, 20, 19, 16, 14, 13], [3, 4, 5, 14, 15, 19, 18], [11, 12, 22, 19, 20], [1, 2, 3, 16, 19], [1, 18, 16, 15, 20, 17, 22], [10, 11, 17, 19, 15], [6, 7, 8, 13, 14], [0, 1, 19, 17, 12]]
theorem checkedRing883_1748 : ReverseStar.ringCheck adjRow883 orders883_1748 = true := by decide +kernel
noncomputable def orders884_1749 : Rules.Star.Rows := [[1, 2, 21, 20, 14, 17, 22], [10, 17, 13, 20, 15], [10, 14, 20, 16, 18], [5, 6, 7, 19, 18, 15, 20], [10, 11, 12, 22, 13, 14], [9, 10, 15, 16, 19], [7, 8, 9, 18, 16], [4, 5, 16, 15, 14, 13, 21], [2, 3, 4, 20, 13], [0, 1, 13, 17, 12]]
theorem checkedRing884_1749 : ReverseStar.ringCheck adjRow884 orders884_1749 = true := by decide +kernel
noncomputable def orders885_1750 : Rules.Star.Rows := [[8, 9, 10, 15, 16, 21, 14], [7, 8, 13, 21, 19, 18, 17], [10, 11, 12, 22, 20, 16, 13], [2, 21, 13, 15, 20], [5, 6, 7, 14, 18], [4, 5, 17, 14, 19], [2, 3, 4, 18, 14, 21], [1, 2, 16, 15, 22], [2, 19, 14, 13, 16], [0, 1, 20, 15, 12]]
theorem checkedRing885_1750 : ReverseStar.ringCheck adjRow885 orders885_1750 = true := by decide +kernel
noncomputable def orders886_1751 : Rules.Star.Rows := [[10, 17, 15, 18, 19], [7, 8, 9, 19, 18], [4, 5, 18, 13, 17, 21, 16], [3, 4, 15, 21, 20], [10, 11, 21, 15, 13], [5, 6, 7, 14, 19, 13, 15], [9, 10, 13, 18, 14], [1, 2, 3, 16, 21, 22], [11, 12, 22, 20, 16, 15, 17], [0, 1, 20, 21, 12]]
theorem checkedRing886_1751 : ReverseStar.ringCheck adjRow886 orders886_1751 = true := by decide +kernel
noncomputable def orders887_1752 : Rules.Star.Rows := [[4, 5, 6, 14, 21], [6, 7, 20, 21, 13], [10, 18, 16, 20, 19], [1, 2, 21, 20, 15, 18, 17], [0, 1, 16, 18, 12], [10, 11, 12, 17, 16, 15], [9, 10, 15, 20, 22], [7, 22, 19, 15, 16, 21, 14], [2, 3, 4, 13, 14, 20, 16], [7, 8, 9, 19, 20]]
theorem checkedRing887_1752 : ReverseStar.ringCheck adjRow887 orders887_1752 = true := by decide +kernel
noncomputable def orders888_1753 : Rules.Star.Rows := [[10, 11, 12, 22, 14, 21, 20], [1, 2, 21, 13, 22], [4, 18, 17, 20, 19], [5, 6, 7, 17, 18], [7, 8, 9, 20, 15, 18, 16], [4, 5, 16, 17, 15], [2, 3, 4, 15, 20, 21], [9, 10, 13, 21, 19, 15, 17], [2, 19, 20, 13, 14], [0, 1, 14, 13, 12]]
theorem checkedRing888_1753 : ReverseStar.ringCheck adjRow888 orders888_1753 = true := by decide +kernel
noncomputable def orders889_1754 : Rules.Star.Rows := [[5, 6, 7, 18, 21, 14], [4, 5, 13, 21, 22], [8, 9, 10, 19, 16, 21, 18], [2, 21, 15, 19, 17], [1, 2, 16, 19, 20], [7, 8, 15, 21, 13], [10, 11, 12, 20, 17, 16, 15], [0, 1, 17, 19, 12], [2, 22, 14, 13, 18, 15, 16], [2, 3, 4, 14, 21]]
theorem checkedRing889_1754 : ReverseStar.ringCheck adjRow889 orders889_1754 = true := by decide +kernel
noncomputable def orders890_1755 : Rules.Star.Rows := [[11, 12, 20, 21, 22, 19, 15], [8, 9, 10, 16, 17, 18], [11, 13, 19, 17, 16], [10, 11, 15, 17, 14], [5, 6, 18, 14, 16, 15, 19], [6, 7, 8, 14, 17], [3, 4, 5, 17, 15, 13, 22], [0, 1, 21, 13, 12], [1, 2, 22, 13, 20], [2, 3, 19, 13, 21]]
theorem checkedRing890_1755 : ReverseStar.ringCheck adjRow890 orders890_1755 = true := by decide +kernel
noncomputable def orders891_1756 : Rules.Star.Rows := [[11, 12, 22, 20, 17, 15, 16], [9, 10, 16, 15, 21], [7, 21, 14, 16, 13, 17, 18], [10, 11, 13, 15, 14], [3, 4, 19, 18, 15, 13, 20], [6, 7, 15, 17, 19], [4, 5, 6, 18, 17], [1, 2, 3, 17, 13, 22], [7, 8, 9, 14, 15], [0, 1, 20, 13, 12]]
theorem checkedRing891_1756 : ReverseStar.ringCheck adjRow891 orders891_1756 = true := by decide +kernel
noncomputable def orders892_1757 : Rules.Star.Rows := [[11, 14, 19, 15, 16], [11, 12, 20, 21, 22, 19, 13], [6, 7, 18, 16, 13, 19, 17], [9, 10, 11, 13, 15, 18], [4, 5, 6, 15, 19], [7, 8, 9, 16, 15], [3, 4, 17, 15, 13, 14, 22], [0, 1, 21, 14, 12], [1, 2, 22, 14, 20], [2, 3, 19, 14, 21]]
theorem checkedRing892_1757 : ReverseStar.ringCheck adjRow892 orders892_1757 = true := by decide +kernel
noncomputable def orders893_1758 : Rules.Star.Rows := [[3, 4, 16, 18, 21], [4, 5, 6, 19, 16], [9, 10, 18, 16, 17], [4, 14, 19, 17, 15, 18, 13], [7, 8, 9, 15, 16, 19], [10, 11, 20, 21, 13, 16, 15], [6, 7, 17, 16, 14], [11, 12, 22, 21, 18], [1, 2, 3, 13, 18, 20, 22], [0, 1, 21, 20, 12]]
theorem checkedRing893_1758 : ReverseStar.ringCheck adjRow893 orders893_1758 = true := by decide +kernel
noncomputable def orders894_1759 : Rules.Star.Rows := [[9, 10, 16, 18, 17], [6, 7, 8, 17, 18], [4, 18, 14, 10, 19, 21, 20], [8, 9, 14, 18, 15], [4, 5, 6, 15, 17, 14, 16], [10, 11, 12, 21, 16], [2, 3, 4, 16, 21, 22], [12, 13, 23, 22, 20, 16, 19], [1, 2, 20, 21, 23], [0, 1, 22, 21, 13]]
theorem checkedRing894_1759 : ReverseStar.ringCheck adjRow894 orders894_1759 = true := by decide +kernel
noncomputable def orders895_1760 : Rules.Star.Rows := [[8, 9, 10, 17, 15], [6, 7, 8, 14, 17, 16, 19], [11, 12, 19, 15, 17], [10, 11, 16, 15, 14], [4, 5, 6, 19, 22, 21], [6, 15, 16, 12, 20, 22, 18], [12, 13, 23, 22, 19], [2, 3, 4, 18, 22], [1, 2, 21, 18, 19, 20, 23], [0, 1, 22, 20, 13]]
theorem checkedRing895_1760 : ReverseStar.ringCheck adjRow895 orders895_1760 = true := by decide +kernel
end DFlat.Cartwheel.Cover

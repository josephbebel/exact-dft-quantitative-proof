-- Tariff table `tar1684`: the values `tariff (κ/144) (1684/1000)` for `κ ≤ 144`. Each knot is a
-- separate `decide +kernel` check through `checkTariffAt_of_fast`; `tar1684_ok` combines them.
import Submission.Selector.PriceFast

namespace Selector

/-- Tariffs at the knots `κ/144`, `κ ≤ 144`, for `γ = 1684/1000`. -/
def tar1684 : List ℚ := [
  (-71583 / 250000000000000000 : ℚ),
  (23824053999974351382834563 / 5819904000000000000000000000 : ℚ),
  (51079938167724709720269077 / 6285496320000000000000000000 : ℚ),
  (112666598795055547566862253 / 9311846400000000000000000000 : ℚ),
  (12580018843168328423225021 / 785687040000000000000000000 : ℚ),
  (4994028075106574795155494649 / 251419852800000000000000000000 : ℚ),
  (68834181111249024524979299 / 2909952000000000000000000000 : ℚ),
  (1377070494481305306775356763 / 50283970560000000000000000000 : ℚ),
  (5083514743573821131172463 / 163684800000000000000000000 : ℚ),
  (59780978292556698831590507 / 1724416000000000000000000000 : ℚ),
  (33363657173878887127068623 / 872985600000000000000000000 : ℚ),
  (26215743298026191126507820311 / 628549632000000000000000000000 : ℚ),
  (2432437311167666283613 / 53888000000000000000000 : ℚ),
  (2439240504922409831469587281 / 50283970560000000000000000000 : ℚ),
  (452381629151589504429331361 / 8729856000000000000000000000 : ℚ),
  (51281374815722125189466003 / 931184640000000000000000000 : ℚ),
  (558791037123805280328929 / 9590906250000000000000000 : ℚ),
  (571697144224624478256252257 / 9311846400000000000000000000 : ℚ),
  (347401336373517998267443 / 5388800000000000000000000 : ℚ),
  (42415018369652469626529385241 / 628549632000000000000000000000 : ℚ),
  (55340032964074867608032069 / 785687040000000000000000000 : ℚ),
  (1707111485101946377813901213 / 23279616000000000000000000000 : ℚ),
  (478750682925336082984093367 / 6285496320000000000000000000 : ℚ),
  (2205391296856039257121531591 / 27935539200000000000000000000 : ℚ),
  (1856583673878823266305969 / 22734000000000000000000000 : ℚ),
  (1060074880885358303444810647 / 12570992640000000000000000000 : ℚ),
  (284584252316033663308375277 / 3273696000000000000000000000 : ℚ),
  (15429422024635549430772753 / 172441600000000000000000000 : ℚ),
  (40141714891425589241568523 / 436492800000000000000000000 : ℚ),
  (59331784006160473566404886329 / 628549632000000000000000000000 : ℚ),
  (56318074219526010385999411 / 581990400000000000000000000 : ℚ),
  (62279415147785445713615591351 / 628549632000000000000000000000 : ℚ),
  (388791566359139430358501 / 3836362500000000000000000 : ℚ),
  (321403706698711720652844239 / 3103948800000000000000000000 : ℚ),
  (4152092834140260663379709881 / 39284352000000000000000000000 : ℚ),
  (1129124455736034345311837449 / 10475827200000000000000000000 : ℚ),
  (1479474306525829154579177 / 13472000000000000000000000 : ℚ),
  (936937378418930487962322101 / 8380661760000000000000000000 : ℚ),
  (4765298780324620361458621 / 41903308800000000000000000 : ℚ),
  (1345445476304053556819347249 / 11639808000000000000000000000 : ℚ),
  (57651715951006912086635273 / 491054400000000000000000000 : ℚ),
  (3120836591635637425329002167 / 26189568000000000000000000000 : ℚ),
  (15632073830197882822950109 / 129331200000000000000000000 : ℚ),
  (380295206350043408640933983 / 3103948800000000000000000000 : ℚ),
  (1218968184941403632145011339 / 9821088000000000000000000000 : ℚ),
  (21669305848911222298503381 / 172441600000000000000000000 : ℚ),
  (19980484411218445770745186273 / 157137408000000000000000000000 : ℚ),
  (646608885648707536459406977 / 5028397056000000000000000000 : ℚ),
  (59098188154843120995569 / 454680000000000000000000 : ℚ),
  (165071621159790064986773513681 / 1257099264000000000000000000000 : ℚ),
  (52088586517468992850542869 / 392843520000000000000000000 : ℚ),
  (6230764698718598730840026207 / 46559232000000000000000000000 : ℚ),
  (88392471654442697235756541 / 654739200000000000000000000 : ℚ),
  (34226518489535057493744447469 / 251419852800000000000000000000 : ℚ),
  (14788084006975234089080271 / 107776000000000000000000000 : ℚ),
  (17378083295316063441006458897 / 125709926400000000000000000000 : ℚ),
  (113939381185905385597822193 / 818424000000000000000000000 : ℚ),
  (261005658869471455580083453 / 1862369280000000000000000000 : ℚ),
  (2216063327642406568159983529 / 15713740800000000000000000000 : ℚ),
  (178330075645378165147373243537 / 1257099264000000000000000000000 : ℚ),
  (6917989921979746132636063 / 48499200000000000000000000 : ℚ),
  (4505954755427901215416871873 / 31427481600000000000000000000 : ℚ),
  (45275552073536234020243847 / 314274816000000000000000000 : ℚ),
  (1996233908517990182707447 / 13795328000000000000000000 : ℚ),
  (11148222376012387979978689 / 76727250000000000000000000 : ℚ),
  (1145872864964072480904135181 / 7856870400000000000000000000 : ℚ),
  (851707572333827873571354949 / 5819904000000000000000000000 : ℚ),
  (410089959659397933254245019 / 2793553920000000000000000000 : ℚ),
  (144574277080679224060300391 / 982108800000000000000000000 : ℚ),
  (3435427673832070018829527031 / 23279616000000000000000000000 : ℚ),
  (4647875597611006840195253467 / 31427481600000000000000000000 : ℚ),
  (93130674268506315256130802221 / 628549632000000000000000000000 : ℚ),
  (49980858813739368539247 / 336800000000000000000000 : ℚ),
  (622630452644162092105270291 / 4190330880000000000000000000 : ℚ),
  (11685723751085574856853088821 / 78568704000000000000000000000 : ℚ),
  (11549406314427019457395199 / 77598720000000000000000000 : ℚ),
  (2924625595451764687028742229 / 19642176000000000000000000000 : ℚ),
  (3743980891867039246303147427 / 25141985280000000000000000000 : ℚ),
  (86652731664499280908152031 / 581990400000000000000000000 : ℚ),
  (62363035185615997999611463129 / 419033088000000000000000000000 : ℚ),
  (9128767646148879106779743 / 61381800000000000000000000 : ℚ),
  (256206543720888278194689549 / 1724416000000000000000000000 : ℚ),
  (2331772949993497851756217109 / 15713740800000000000000000000 : ℚ),
  (18625946269894202491531717573 / 125709926400000000000000000000 : ℚ),
  (3985081355103129728694607 / 26944000000000000000000000 : ℚ),
  (18554782094397220139397827683 / 125709926400000000000000000000 : ℚ),
  (23139945617300699795258959777 / 157137408000000000000000000000 : ℚ),
  (273546214352249450726050421 / 1862369280000000000000000000 : ℚ),
  (2397405176714583282491467 / 16368480000000000000000000 : ℚ),
  (1699547604132618338073739429 / 11639808000000000000000000000 : ℚ),
  (3136753661620824647304677 / 21555200000000000000000000 : ℚ),
  (91137111192146633117347469351 / 628549632000000000000000000000 : ℚ),
  (37826644929826169033546303 / 261895680000000000000000000 : ℚ),
  (83711574619035346193047831 / 581990400000000000000000000 : ℚ),
  (1500183721042381989751337897 / 10475827200000000000000000000 : ℚ),
  (35836707804640590616727852249 / 251419852800000000000000000000 : ℚ),
  (33588547999822451557537 / 236812500000000000000000 : ℚ),
  (35475578561818702247428831801 / 251419852800000000000000000000 : ℚ),
  (9800653697707939085913227 / 69838848000000000000000000 : ℚ),
  (48121841488067193686026121 / 344883200000000000000000000 : ℚ),
  (27243036636870155022624931 / 196421760000000000000000000 : ℚ),
  (57755412409029994191614395543 / 419033088000000000000000000000 : ℚ),
  (53128710975528543627088393 / 387993600000000000000000000 : ℚ),
  (17096829566162193099461375707 / 125709926400000000000000000000 : ℚ),
  (331563583495600061410510961 / 2455272000000000000000000000 : ℚ),
  (624127040800086005602668611 / 4655923200000000000000000000 : ℚ),
  (20903754194978981172784771139 / 157137408000000000000000000000 : ℚ),
  (11060550021925343059541970389 / 83806617600000000000000000000 : ℚ),
  (705373148412155999153499 / 5388800000000000000000000 : ℚ),
  (163154122231050164055535049153 / 1257099264000000000000000000000 : ℚ),
  (2021534587388903162106204259 / 15713740800000000000000000000 : ℚ),
  (1483850695597881304959353747 / 11639808000000000000000000000 : ℚ),
  (1550331425713122999818881 / 12276360000000000000000000 : ℚ),
  (698744202173193089442478117 / 5587107840000000000000000000 : ℚ),
  (240195811712093835494843693 / 1939968000000000000000000000 : ℚ),
  (15404274631182171345593039773 / 125709926400000000000000000000 : ℚ),
  (793778706615385498612249763 / 6547392000000000000000000000 : ℚ),
  (41354092081036632350480039 / 344883200000000000000000000 : ℚ),
  (931460563089299854109338231 / 7856870400000000000000000000 : ℚ),
  (5892002608510353595494805507 / 50283970560000000000000000000 : ℚ),
  (350924164251264802084693 / 3031200000000000000000000 : ℚ),
  (3992771646253510323572717269 / 34919424000000000000000000000 : ℚ),
  (886962935002724017958648219 / 7856870400000000000000000000 : ℚ),
  (1037471209864214888010507841 / 9311846400000000000000000000 : ℚ),
  (9595408437121768895942501 / 87298560000000000000000000 : ℚ),
  (1090082745627467554499846993 / 10056794112000000000000000000 : ℚ),
  (23031286972078103281541283 / 215552000000000000000000000 : ℚ),
  (6617435696541378153651192743 / 62854963200000000000000000000 : ℚ),
  (1591205460306085821706123 / 15345450000000000000000000 : ℚ),
  (594108513400902467872189739 / 5819904000000000000000000000 : ℚ),
  (3156920894256009087623955223 / 31427481600000000000000000000 : ℚ),
  (31050049732290790942878758167 / 314274816000000000000000000000 : ℚ),
  (1766463878085039196097231 / 18187200000000000000000000 : ℚ),
  (2666014255284762253277543351 / 27935539200000000000000000000 : ℚ),
  (981821868471186801257392543 / 10475827200000000000000000000 : ℚ),
  (6345260896399288444088353 / 68976640000000000000000000 : ℚ),
  (6923971834472305587108491 / 76727250000000000000000000 : ℚ),
  (370729974219931002702996013 / 4190330880000000000000000000 : ℚ),
  (20180136059136414438582719 / 232796160000000000000000000 : ℚ),
  (21340804260767279560063354939 / 251419852800000000000000000000 : ℚ),
  (5438192141543921580711697 / 65473920000000000000000000 : ℚ),
  (630252919278841498496665303 / 7759872000000000000000000000 : ℚ),
  (8660373708434043284816117 / 109123200000000000000000000 : ℚ),
  (6494221048242047715961087367 / 83806617600000000000000000000 : ℚ),
  (6365662530397157182671 / 84200000000000000000000 : ℚ)]

/-! One kernel check per knot (bounded kernel caches). -/

theorem tar1684_k0 : checkTariffAt (1684 / 1000) tar1684 0 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k1 : checkTariffAt (1684 / 1000) tar1684 1 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k2 : checkTariffAt (1684 / 1000) tar1684 2 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k3 : checkTariffAt (1684 / 1000) tar1684 3 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k4 : checkTariffAt (1684 / 1000) tar1684 4 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k5 : checkTariffAt (1684 / 1000) tar1684 5 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k6 : checkTariffAt (1684 / 1000) tar1684 6 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k7 : checkTariffAt (1684 / 1000) tar1684 7 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k8 : checkTariffAt (1684 / 1000) tar1684 8 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k9 : checkTariffAt (1684 / 1000) tar1684 9 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k10 : checkTariffAt (1684 / 1000) tar1684 10 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k11 : checkTariffAt (1684 / 1000) tar1684 11 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k12 : checkTariffAt (1684 / 1000) tar1684 12 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k13 : checkTariffAt (1684 / 1000) tar1684 13 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k14 : checkTariffAt (1684 / 1000) tar1684 14 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k15 : checkTariffAt (1684 / 1000) tar1684 15 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k16 : checkTariffAt (1684 / 1000) tar1684 16 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k17 : checkTariffAt (1684 / 1000) tar1684 17 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k18 : checkTariffAt (1684 / 1000) tar1684 18 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k19 : checkTariffAt (1684 / 1000) tar1684 19 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k20 : checkTariffAt (1684 / 1000) tar1684 20 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k21 : checkTariffAt (1684 / 1000) tar1684 21 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k22 : checkTariffAt (1684 / 1000) tar1684 22 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k23 : checkTariffAt (1684 / 1000) tar1684 23 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k24 : checkTariffAt (1684 / 1000) tar1684 24 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k25 : checkTariffAt (1684 / 1000) tar1684 25 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k26 : checkTariffAt (1684 / 1000) tar1684 26 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k27 : checkTariffAt (1684 / 1000) tar1684 27 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k28 : checkTariffAt (1684 / 1000) tar1684 28 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k29 : checkTariffAt (1684 / 1000) tar1684 29 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k30 : checkTariffAt (1684 / 1000) tar1684 30 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k31 : checkTariffAt (1684 / 1000) tar1684 31 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k32 : checkTariffAt (1684 / 1000) tar1684 32 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k33 : checkTariffAt (1684 / 1000) tar1684 33 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k34 : checkTariffAt (1684 / 1000) tar1684 34 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k35 : checkTariffAt (1684 / 1000) tar1684 35 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k36 : checkTariffAt (1684 / 1000) tar1684 36 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k37 : checkTariffAt (1684 / 1000) tar1684 37 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k38 : checkTariffAt (1684 / 1000) tar1684 38 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k39 : checkTariffAt (1684 / 1000) tar1684 39 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k40 : checkTariffAt (1684 / 1000) tar1684 40 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k41 : checkTariffAt (1684 / 1000) tar1684 41 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k42 : checkTariffAt (1684 / 1000) tar1684 42 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k43 : checkTariffAt (1684 / 1000) tar1684 43 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k44 : checkTariffAt (1684 / 1000) tar1684 44 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k45 : checkTariffAt (1684 / 1000) tar1684 45 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k46 : checkTariffAt (1684 / 1000) tar1684 46 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k47 : checkTariffAt (1684 / 1000) tar1684 47 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k48 : checkTariffAt (1684 / 1000) tar1684 48 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k49 : checkTariffAt (1684 / 1000) tar1684 49 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k50 : checkTariffAt (1684 / 1000) tar1684 50 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k51 : checkTariffAt (1684 / 1000) tar1684 51 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k52 : checkTariffAt (1684 / 1000) tar1684 52 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k53 : checkTariffAt (1684 / 1000) tar1684 53 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k54 : checkTariffAt (1684 / 1000) tar1684 54 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k55 : checkTariffAt (1684 / 1000) tar1684 55 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k56 : checkTariffAt (1684 / 1000) tar1684 56 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k57 : checkTariffAt (1684 / 1000) tar1684 57 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k58 : checkTariffAt (1684 / 1000) tar1684 58 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k59 : checkTariffAt (1684 / 1000) tar1684 59 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k60 : checkTariffAt (1684 / 1000) tar1684 60 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k61 : checkTariffAt (1684 / 1000) tar1684 61 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k62 : checkTariffAt (1684 / 1000) tar1684 62 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k63 : checkTariffAt (1684 / 1000) tar1684 63 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k64 : checkTariffAt (1684 / 1000) tar1684 64 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k65 : checkTariffAt (1684 / 1000) tar1684 65 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k66 : checkTariffAt (1684 / 1000) tar1684 66 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k67 : checkTariffAt (1684 / 1000) tar1684 67 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k68 : checkTariffAt (1684 / 1000) tar1684 68 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k69 : checkTariffAt (1684 / 1000) tar1684 69 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k70 : checkTariffAt (1684 / 1000) tar1684 70 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k71 : checkTariffAt (1684 / 1000) tar1684 71 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k72 : checkTariffAt (1684 / 1000) tar1684 72 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k73 : checkTariffAt (1684 / 1000) tar1684 73 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k74 : checkTariffAt (1684 / 1000) tar1684 74 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k75 : checkTariffAt (1684 / 1000) tar1684 75 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k76 : checkTariffAt (1684 / 1000) tar1684 76 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k77 : checkTariffAt (1684 / 1000) tar1684 77 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k78 : checkTariffAt (1684 / 1000) tar1684 78 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k79 : checkTariffAt (1684 / 1000) tar1684 79 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k80 : checkTariffAt (1684 / 1000) tar1684 80 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k81 : checkTariffAt (1684 / 1000) tar1684 81 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k82 : checkTariffAt (1684 / 1000) tar1684 82 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k83 : checkTariffAt (1684 / 1000) tar1684 83 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k84 : checkTariffAt (1684 / 1000) tar1684 84 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k85 : checkTariffAt (1684 / 1000) tar1684 85 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k86 : checkTariffAt (1684 / 1000) tar1684 86 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k87 : checkTariffAt (1684 / 1000) tar1684 87 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k88 : checkTariffAt (1684 / 1000) tar1684 88 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k89 : checkTariffAt (1684 / 1000) tar1684 89 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k90 : checkTariffAt (1684 / 1000) tar1684 90 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k91 : checkTariffAt (1684 / 1000) tar1684 91 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k92 : checkTariffAt (1684 / 1000) tar1684 92 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k93 : checkTariffAt (1684 / 1000) tar1684 93 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k94 : checkTariffAt (1684 / 1000) tar1684 94 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k95 : checkTariffAt (1684 / 1000) tar1684 95 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k96 : checkTariffAt (1684 / 1000) tar1684 96 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k97 : checkTariffAt (1684 / 1000) tar1684 97 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k98 : checkTariffAt (1684 / 1000) tar1684 98 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k99 : checkTariffAt (1684 / 1000) tar1684 99 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k100 : checkTariffAt (1684 / 1000) tar1684 100 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k101 : checkTariffAt (1684 / 1000) tar1684 101 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k102 : checkTariffAt (1684 / 1000) tar1684 102 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k103 : checkTariffAt (1684 / 1000) tar1684 103 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k104 : checkTariffAt (1684 / 1000) tar1684 104 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k105 : checkTariffAt (1684 / 1000) tar1684 105 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k106 : checkTariffAt (1684 / 1000) tar1684 106 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k107 : checkTariffAt (1684 / 1000) tar1684 107 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k108 : checkTariffAt (1684 / 1000) tar1684 108 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k109 : checkTariffAt (1684 / 1000) tar1684 109 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k110 : checkTariffAt (1684 / 1000) tar1684 110 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k111 : checkTariffAt (1684 / 1000) tar1684 111 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k112 : checkTariffAt (1684 / 1000) tar1684 112 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k113 : checkTariffAt (1684 / 1000) tar1684 113 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k114 : checkTariffAt (1684 / 1000) tar1684 114 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k115 : checkTariffAt (1684 / 1000) tar1684 115 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k116 : checkTariffAt (1684 / 1000) tar1684 116 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k117 : checkTariffAt (1684 / 1000) tar1684 117 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k118 : checkTariffAt (1684 / 1000) tar1684 118 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k119 : checkTariffAt (1684 / 1000) tar1684 119 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k120 : checkTariffAt (1684 / 1000) tar1684 120 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k121 : checkTariffAt (1684 / 1000) tar1684 121 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k122 : checkTariffAt (1684 / 1000) tar1684 122 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k123 : checkTariffAt (1684 / 1000) tar1684 123 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k124 : checkTariffAt (1684 / 1000) tar1684 124 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k125 : checkTariffAt (1684 / 1000) tar1684 125 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k126 : checkTariffAt (1684 / 1000) tar1684 126 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k127 : checkTariffAt (1684 / 1000) tar1684 127 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k128 : checkTariffAt (1684 / 1000) tar1684 128 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k129 : checkTariffAt (1684 / 1000) tar1684 129 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k130 : checkTariffAt (1684 / 1000) tar1684 130 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k131 : checkTariffAt (1684 / 1000) tar1684 131 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k132 : checkTariffAt (1684 / 1000) tar1684 132 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k133 : checkTariffAt (1684 / 1000) tar1684 133 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k134 : checkTariffAt (1684 / 1000) tar1684 134 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k135 : checkTariffAt (1684 / 1000) tar1684 135 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k136 : checkTariffAt (1684 / 1000) tar1684 136 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k137 : checkTariffAt (1684 / 1000) tar1684 137 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k138 : checkTariffAt (1684 / 1000) tar1684 138 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k139 : checkTariffAt (1684 / 1000) tar1684 139 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k140 : checkTariffAt (1684 / 1000) tar1684 140 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k141 : checkTariffAt (1684 / 1000) tar1684 141 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k142 : checkTariffAt (1684 / 1000) tar1684 142 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k143 : checkTariffAt (1684 / 1000) tar1684 143 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1684_k144 : checkTariffAt (1684 / 1000) tar1684 144 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)

theorem tar1684_ok : checkTariffs (1684 / 1000) tar1684 = true :=
  checkTariffs_of_at (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append tar1684_k0
    tar1684_k1)
    tar1684_k2)
    tar1684_k3)
    tar1684_k4)
    tar1684_k5)
    tar1684_k6)
    tar1684_k7)
    tar1684_k8)
    tar1684_k9)
    tar1684_k10)
    tar1684_k11)
    tar1684_k12)
    tar1684_k13)
    tar1684_k14)
    tar1684_k15)
    tar1684_k16)
    tar1684_k17)
    tar1684_k18)
    tar1684_k19)
    tar1684_k20)
    tar1684_k21)
    tar1684_k22)
    tar1684_k23)
    tar1684_k24)
    tar1684_k25)
    tar1684_k26)
    tar1684_k27)
    tar1684_k28)
    tar1684_k29)
    tar1684_k30)
    tar1684_k31)
    tar1684_k32)
    tar1684_k33)
    tar1684_k34)
    tar1684_k35)
    tar1684_k36)
    tar1684_k37)
    tar1684_k38)
    tar1684_k39)
    tar1684_k40)
    tar1684_k41)
    tar1684_k42)
    tar1684_k43)
    tar1684_k44)
    tar1684_k45)
    tar1684_k46)
    tar1684_k47)
    tar1684_k48)
    tar1684_k49)
    tar1684_k50)
    tar1684_k51)
    tar1684_k52)
    tar1684_k53)
    tar1684_k54)
    tar1684_k55)
    tar1684_k56)
    tar1684_k57)
    tar1684_k58)
    tar1684_k59)
    tar1684_k60)
    tar1684_k61)
    tar1684_k62)
    tar1684_k63)
    tar1684_k64)
    tar1684_k65)
    tar1684_k66)
    tar1684_k67)
    tar1684_k68)
    tar1684_k69)
    tar1684_k70)
    tar1684_k71)
    tar1684_k72)
    tar1684_k73)
    tar1684_k74)
    tar1684_k75)
    tar1684_k76)
    tar1684_k77)
    tar1684_k78)
    tar1684_k79)
    tar1684_k80)
    tar1684_k81)
    tar1684_k82)
    tar1684_k83)
    tar1684_k84)
    tar1684_k85)
    tar1684_k86)
    tar1684_k87)
    tar1684_k88)
    tar1684_k89)
    tar1684_k90)
    tar1684_k91)
    tar1684_k92)
    tar1684_k93)
    tar1684_k94)
    tar1684_k95)
    tar1684_k96)
    tar1684_k97)
    tar1684_k98)
    tar1684_k99)
    tar1684_k100)
    tar1684_k101)
    tar1684_k102)
    tar1684_k103)
    tar1684_k104)
    tar1684_k105)
    tar1684_k106)
    tar1684_k107)
    tar1684_k108)
    tar1684_k109)
    tar1684_k110)
    tar1684_k111)
    tar1684_k112)
    tar1684_k113)
    tar1684_k114)
    tar1684_k115)
    tar1684_k116)
    tar1684_k117)
    tar1684_k118)
    tar1684_k119)
    tar1684_k120)
    tar1684_k121)
    tar1684_k122)
    tar1684_k123)
    tar1684_k124)
    tar1684_k125)
    tar1684_k126)
    tar1684_k127)
    tar1684_k128)
    tar1684_k129)
    tar1684_k130)
    tar1684_k131)
    tar1684_k132)
    tar1684_k133)
    tar1684_k134)
    tar1684_k135)
    tar1684_k136)
    tar1684_k137)
    tar1684_k138)
    tar1684_k139)
    tar1684_k140)
    tar1684_k141)
    tar1684_k142)
    tar1684_k143)
    tar1684_k144)

end Selector

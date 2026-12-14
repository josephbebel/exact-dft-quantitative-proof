-- Tariff table `tar1700`: the values `tariff (κ/144) (1700/1000)` for `κ ≤ 144`. Each knot is a
-- separate `decide +kernel` check through `checkTariffAt_of_fast`; `tar1700_ok` combines them.
import Submission.Selector.PriceFast

namespace Selector

/-- Tariffs at the knots `κ/144`, `κ ≤ 144`, for `γ = 1700/1000`. -/
def tar1700 : List ℚ := [
  (-71583 / 250000000000000000 : ℚ),
  (205854133766066502206441341 / 50761728000000000000000000000 : ℚ),
  (425725758997228282376467 / 52876800000000000000000000 : ℚ),
  (281726094969764156719667 / 23500800000000000000000000 : ℚ),
  (1398177101626869533167393 / 88128000000000000000000000 : ℚ),
  (39966520735431854231075707 / 2030469120000000000000000000 : ℚ),
  (1836372110921111429703947 / 78336000000000000000000000 : ℚ),
  (34444261576933975202924087 / 1269043200000000000000000000 : ℚ),
  (203459574468139390470217 / 6609600000000000000000000 : ℚ),
  (1196412362865773140236499 / 34816000000000000000000000 : ℚ),
  (9615864072725844451761377 / 253808640000000000000000000 : ℚ),
  (104949197616555561320869957 / 2538086400000000000000000000 : ℚ),
  (26294058664002524316391 / 587520000000000000000000 : ℚ),
  (16277635798751080132862387 / 338411520000000000000000000 : ℚ),
  (163031552310620779836713183 / 3172608000000000000000000000 : ℚ),
  (10268111937562355666266577 / 188006400000000000000000000 : ℚ),
  (716139416816655946963549 / 12393000000000000000000000 : ℚ),
  (18183889480651614042703303 / 298598400000000000000000000 : ℚ),
  (27831438266537671225311 / 435200000000000000000000 : ℚ),
  (283192242605901749564829769 / 4230144000000000000000000000 : ℚ),
  (739044175639787282589097 / 10575360000000000000000000 : ℚ),
  (15199924635378917798213107 / 208896000000000000000000000 : ℚ),
  (3552614375319009637209641 / 47001600000000000000000000 : ℚ),
  (88381013180765759713284959 / 1128038400000000000000000000 : ℚ),
  (148819309481367442423837 / 1836000000000000000000000 : ℚ),
  (169962570888851332872534079 / 2030469120000000000000000000 : ℚ),
  (91264138810359391888536713 / 1057536000000000000000000000 : ℚ),
  (618574599916210041886159 / 6963200000000000000000000 : ℚ),
  (14485201582958503027431107 / 158630400000000000000000000 : ℚ),
  (264347540614200562920427913 / 2820096000000000000000000000 : ℚ),
  (2258515220889969176392901 / 23500800000000000000000000 : ℚ),
  (277538146224574639145167739 / 2820096000000000000000000000 : ℚ),
  (62379736274985347156399 / 619650000000000000000000 : ℚ),
  (9669978288305144689773761 / 94003200000000000000000000 : ℚ),
  (13065242850666536539534133 / 124416000000000000000000000 : ℚ),
  (1087330465404376264752504863 / 10152345600000000000000000000 : ℚ),
  (118739287769167153596111 / 1088000000000000000000000 : ℚ),
  (7050469029310637055198503 / 63452160000000000000000000 : ℚ),
  (28690450705641396996976429 / 253808640000000000000000000 : ℚ),
  (216039185760081718531995001 / 1880064000000000000000000000 : ℚ),
  (771522418198215241329271 / 6609600000000000000000000 : ℚ),
  (1503701550620914453118072563 / 12690432000000000000000000000 : ℚ),
  (7062053197273851699923 / 58752000000000000000000 : ℚ),
  (1237145912608997792664770563 / 10152345600000000000000000000 : ℚ),
  (48962245053554399972239867 / 396576000000000000000000000 : ℚ),
  (1740999172028773557598637 / 13926400000000000000000000 : ℚ),
  (802758532099800124685369881 / 6345216000000000000000000000 : ℚ),
  (1299112254730571450216913707 / 10152345600000000000000000000 : ℚ),
  (11875065726000946188607 / 91800000000000000000000 : ℚ),
  (165867725040248911114329517 / 1269043200000000000000000000 : ℚ),
  (1861220832890069649364559 / 14100480000000000000000000 : ℚ),
  (14735316551616390403791623 / 110592000000000000000000000 : ℚ),
  (10662611041672291397659759 / 79315200000000000000000000 : ℚ),
  (1376418735091138535483777333 / 10152345600000000000000000000 : ℚ),
  (297393462205066929974167 / 2176000000000000000000000 : ℚ),
  (155346463341242443547937467 / 1128038400000000000000000000 : ℚ),
  (6876073341039516576759733 / 49572000000000000000000000 : ℚ),
  (13128030646865654198734633 / 94003200000000000000000000 : ℚ),
  (29728001983232289766393051 / 211507200000000000000000000 : ℚ),
  (2392622775921354248616373943 / 16920576000000000000000000000 : ℚ),
  (26108932691942239509281 / 183600000000000000000000 : ℚ),
  (1814231596089818029007967487 / 12690432000000000000000000000 : ℚ),
  (7292872256503422203835059 / 50761728000000000000000000 : ℚ),
  (16080007411968559992627 / 111411200000000000000000 : ℚ),
  (449077632611995907302417 / 3098250000000000000000000 : ℚ),
  (41036634672729977493907127 / 282009600000000000000000000 : ℚ),
  (5720054587460604159715387 / 39168000000000000000000000 : ℚ),
  (247916533619439943824294937 / 1692057600000000000000000000 : ℚ),
  (68561844745695646254631 / 466560000000000000000000 : ℚ),
  (277011393746370810591221447 / 1880064000000000000000000000 : ℚ),
  (93710645840720739442006079 / 634521600000000000000000000 : ℚ),
  (7512179805145771423509678971 / 50761728000000000000000000000 : ℚ),
  (2016169176092145438499 / 13600000000000000000000 : ℚ),
  (1507252960070488775889135901 / 10152345600000000000000000000 : ℚ),
  (52396250549567109451096379 / 352512000000000000000000000 : ℚ),
  (1118772784066517199687383 / 7520256000000000000000000 : ℚ),
  (118066450665436456013720789 / 793152000000000000000000000 : ℚ),
  (1511737839908074372832806631 / 10152345600000000000000000000 : ℚ),
  (36453727315280570368373 / 244800000000000000000000 : ℚ),
  (2519113174358780334700748267 / 16920576000000000000000000000 : ℚ),
  (122942589918656393287183 / 826200000000000000000000 : ℚ),
  (517683415190259477565183 / 3481600000000000000000000 : ℚ),
  (188501341665901960333300397 / 1269043200000000000000000000 : ℚ),
  (753030092067687047465748071 / 5076172800000000000000000000 : ℚ),
  (4351033430256466374796819 / 29376000000000000000000000 : ℚ),
  (5886218078354949193798687 / 39813120000000000000000000 : ℚ),
  (187233690939039127636248811 / 1269043200000000000000000000 : ℚ),
  (2213885754880797310764917 / 15040512000000000000000000 : ℚ),
  (24259434623214258844021 / 165240000000000000000000 : ℚ),
  (743126924367890483224668341 / 5076172800000000000000000000 : ℚ),
  (2540533999083066190019 / 17408000000000000000000 : ℚ),
  (7383301952548925360951039567 / 50761728000000000000000000000 : ℚ),
  (7663128775063532417458661 / 52876800000000000000000000 : ℚ),
  (54282385943305188635819747 / 376012800000000000000000000 : ℚ),
  (228058666567451511109650889 / 1586304000000000000000000000 : ℚ),
  (80732102701523166787804667 / 564019200000000000000000000 : ℚ),
  (16348781481625687566151 / 114750000000000000000000 : ℚ),
  (15992806248194130336912757 / 112803840000000000000000000 : ℚ),
  (178991606838761674333543849 / 1269043200000000000000000000 : ℚ),
  (1953608237854276596434953 / 13926400000000000000000000 : ℚ),
  (368775829381855265549501 / 2643840000000000000000000 : ℚ),
  (3519232895758724147269065277 / 25380864000000000000000000000 : ℚ),
  (76196420776344954851683 / 552960000000000000000000 : ℚ),
  (115826876640220675036986953 / 846028800000000000000000000 : ℚ),
  (13482087965454418284210493 / 99144000000000000000000000 : ℚ),
  (1015481547280016740781123 / 7520256000000000000000000 : ℚ),
  (850580809305879204235671169 / 6345216000000000000000000000 : ℚ),
  (45021911645546351972974423 / 338411520000000000000000000 : ℚ),
  (3590342525986643237461 / 27200000000000000000000 : ℚ),
  (443075218002189734856939323 / 3384115200000000000000000000 : ℚ),
  (20594901660442272606431383 / 158630400000000000000000000 : ℚ),
  (241969668578563705275317129 / 1880064000000000000000000000 : ℚ),
  (63228371205002992809839 / 495720000000000000000000 : ℚ),
  (256584013513805035953730871 / 2030469120000000000000000000 : ℚ),
  (7353293637765463366890353 / 58752000000000000000000000 : ℚ),
  (629054052212135661633764431 / 5076172800000000000000000000 : ℚ),
  (6080570265381067042100173 / 49572000000000000000000000 : ℚ),
  (105643948703843576558647 / 870400000000000000000000 : ℚ),
  (1523628241723022412107627 / 12690432000000000000000000 : ℚ),
  (8862641998301186879525857 / 74649600000000000000000000 : ℚ),
  (10773699311553080159443 / 91800000000000000000000 : ℚ),
  (735877055674419540462681913 / 6345216000000000000000000000 : ℚ),
  (72692379436159235600884991 / 634521600000000000000000000 : ℚ),
  (7089586672937161557549853 / 62668800000000000000000000 : ℚ),
  (2767851382536637104967229 / 24786000000000000000000000 : ℚ),
  (7457856264674894383166461 / 67682304000000000000000000 : ℚ),
  (236500402894816438577873 / 2176000000000000000000000 : ℚ),
  (362643043422573701377772201 / 3384115200000000000000000000 : ℚ),
  (511274652602986938637 / 4841015625000000000000 : ℚ),
  (195610096969485702893773579 / 1880064000000000000000000000 : ℚ),
  (65009647441280136040165159 / 634521600000000000000000000 : ℚ),
  (1023803789715538893317848097 / 10152345600000000000000000000 : ℚ),
  (194299078533532483685083 / 1958400000000000000000000 : ℚ),
  (495242925462560289066410371 / 5076172800000000000000000000 : ℚ),
  (304226765232130242001016737 / 3172608000000000000000000000 : ℚ),
  (32797303701424067083559 / 348160000000000000000000 : ℚ),
  (998924053040341387733 / 10800000000000000000000 : ℚ),
  (184296554706392914072439453 / 2030469120000000000000000000 : ℚ),
  (836814333090933744508019 / 9400320000000000000000000 : ℚ),
  (177170837305761023489245157 / 2030469120000000000000000000 : ℚ),
  (2711782403691757886814407 / 31726080000000000000000000 : ℚ),
  (157316941770885715349525009 / 1880064000000000000000000000 : ℚ),
  (34628373997095639717235117 / 423014400000000000000000000 : ℚ),
  (812482262714931933100540781 / 10152345600000000000000000000 : ℚ),
  (664537008825326083069 / 8500000000000000000000 : ℚ)]

/-! One kernel check per knot (bounded kernel caches). -/

theorem tar1700_k0 : checkTariffAt (1700 / 1000) tar1700 0 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k1 : checkTariffAt (1700 / 1000) tar1700 1 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k2 : checkTariffAt (1700 / 1000) tar1700 2 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k3 : checkTariffAt (1700 / 1000) tar1700 3 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k4 : checkTariffAt (1700 / 1000) tar1700 4 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k5 : checkTariffAt (1700 / 1000) tar1700 5 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k6 : checkTariffAt (1700 / 1000) tar1700 6 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k7 : checkTariffAt (1700 / 1000) tar1700 7 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k8 : checkTariffAt (1700 / 1000) tar1700 8 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k9 : checkTariffAt (1700 / 1000) tar1700 9 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k10 : checkTariffAt (1700 / 1000) tar1700 10 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k11 : checkTariffAt (1700 / 1000) tar1700 11 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k12 : checkTariffAt (1700 / 1000) tar1700 12 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k13 : checkTariffAt (1700 / 1000) tar1700 13 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k14 : checkTariffAt (1700 / 1000) tar1700 14 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k15 : checkTariffAt (1700 / 1000) tar1700 15 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k16 : checkTariffAt (1700 / 1000) tar1700 16 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k17 : checkTariffAt (1700 / 1000) tar1700 17 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k18 : checkTariffAt (1700 / 1000) tar1700 18 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k19 : checkTariffAt (1700 / 1000) tar1700 19 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k20 : checkTariffAt (1700 / 1000) tar1700 20 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k21 : checkTariffAt (1700 / 1000) tar1700 21 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k22 : checkTariffAt (1700 / 1000) tar1700 22 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k23 : checkTariffAt (1700 / 1000) tar1700 23 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k24 : checkTariffAt (1700 / 1000) tar1700 24 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k25 : checkTariffAt (1700 / 1000) tar1700 25 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k26 : checkTariffAt (1700 / 1000) tar1700 26 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k27 : checkTariffAt (1700 / 1000) tar1700 27 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k28 : checkTariffAt (1700 / 1000) tar1700 28 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k29 : checkTariffAt (1700 / 1000) tar1700 29 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k30 : checkTariffAt (1700 / 1000) tar1700 30 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k31 : checkTariffAt (1700 / 1000) tar1700 31 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k32 : checkTariffAt (1700 / 1000) tar1700 32 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k33 : checkTariffAt (1700 / 1000) tar1700 33 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k34 : checkTariffAt (1700 / 1000) tar1700 34 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k35 : checkTariffAt (1700 / 1000) tar1700 35 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k36 : checkTariffAt (1700 / 1000) tar1700 36 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k37 : checkTariffAt (1700 / 1000) tar1700 37 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k38 : checkTariffAt (1700 / 1000) tar1700 38 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k39 : checkTariffAt (1700 / 1000) tar1700 39 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k40 : checkTariffAt (1700 / 1000) tar1700 40 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k41 : checkTariffAt (1700 / 1000) tar1700 41 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k42 : checkTariffAt (1700 / 1000) tar1700 42 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k43 : checkTariffAt (1700 / 1000) tar1700 43 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k44 : checkTariffAt (1700 / 1000) tar1700 44 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k45 : checkTariffAt (1700 / 1000) tar1700 45 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k46 : checkTariffAt (1700 / 1000) tar1700 46 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k47 : checkTariffAt (1700 / 1000) tar1700 47 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k48 : checkTariffAt (1700 / 1000) tar1700 48 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k49 : checkTariffAt (1700 / 1000) tar1700 49 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k50 : checkTariffAt (1700 / 1000) tar1700 50 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k51 : checkTariffAt (1700 / 1000) tar1700 51 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k52 : checkTariffAt (1700 / 1000) tar1700 52 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k53 : checkTariffAt (1700 / 1000) tar1700 53 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k54 : checkTariffAt (1700 / 1000) tar1700 54 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k55 : checkTariffAt (1700 / 1000) tar1700 55 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k56 : checkTariffAt (1700 / 1000) tar1700 56 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k57 : checkTariffAt (1700 / 1000) tar1700 57 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k58 : checkTariffAt (1700 / 1000) tar1700 58 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k59 : checkTariffAt (1700 / 1000) tar1700 59 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k60 : checkTariffAt (1700 / 1000) tar1700 60 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k61 : checkTariffAt (1700 / 1000) tar1700 61 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k62 : checkTariffAt (1700 / 1000) tar1700 62 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k63 : checkTariffAt (1700 / 1000) tar1700 63 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k64 : checkTariffAt (1700 / 1000) tar1700 64 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k65 : checkTariffAt (1700 / 1000) tar1700 65 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k66 : checkTariffAt (1700 / 1000) tar1700 66 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k67 : checkTariffAt (1700 / 1000) tar1700 67 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k68 : checkTariffAt (1700 / 1000) tar1700 68 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k69 : checkTariffAt (1700 / 1000) tar1700 69 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k70 : checkTariffAt (1700 / 1000) tar1700 70 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k71 : checkTariffAt (1700 / 1000) tar1700 71 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k72 : checkTariffAt (1700 / 1000) tar1700 72 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k73 : checkTariffAt (1700 / 1000) tar1700 73 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k74 : checkTariffAt (1700 / 1000) tar1700 74 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k75 : checkTariffAt (1700 / 1000) tar1700 75 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k76 : checkTariffAt (1700 / 1000) tar1700 76 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k77 : checkTariffAt (1700 / 1000) tar1700 77 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k78 : checkTariffAt (1700 / 1000) tar1700 78 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k79 : checkTariffAt (1700 / 1000) tar1700 79 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k80 : checkTariffAt (1700 / 1000) tar1700 80 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k81 : checkTariffAt (1700 / 1000) tar1700 81 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k82 : checkTariffAt (1700 / 1000) tar1700 82 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k83 : checkTariffAt (1700 / 1000) tar1700 83 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k84 : checkTariffAt (1700 / 1000) tar1700 84 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k85 : checkTariffAt (1700 / 1000) tar1700 85 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k86 : checkTariffAt (1700 / 1000) tar1700 86 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k87 : checkTariffAt (1700 / 1000) tar1700 87 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k88 : checkTariffAt (1700 / 1000) tar1700 88 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k89 : checkTariffAt (1700 / 1000) tar1700 89 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k90 : checkTariffAt (1700 / 1000) tar1700 90 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k91 : checkTariffAt (1700 / 1000) tar1700 91 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k92 : checkTariffAt (1700 / 1000) tar1700 92 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k93 : checkTariffAt (1700 / 1000) tar1700 93 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k94 : checkTariffAt (1700 / 1000) tar1700 94 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k95 : checkTariffAt (1700 / 1000) tar1700 95 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k96 : checkTariffAt (1700 / 1000) tar1700 96 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k97 : checkTariffAt (1700 / 1000) tar1700 97 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k98 : checkTariffAt (1700 / 1000) tar1700 98 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k99 : checkTariffAt (1700 / 1000) tar1700 99 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k100 : checkTariffAt (1700 / 1000) tar1700 100 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k101 : checkTariffAt (1700 / 1000) tar1700 101 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k102 : checkTariffAt (1700 / 1000) tar1700 102 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k103 : checkTariffAt (1700 / 1000) tar1700 103 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k104 : checkTariffAt (1700 / 1000) tar1700 104 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k105 : checkTariffAt (1700 / 1000) tar1700 105 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k106 : checkTariffAt (1700 / 1000) tar1700 106 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k107 : checkTariffAt (1700 / 1000) tar1700 107 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k108 : checkTariffAt (1700 / 1000) tar1700 108 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k109 : checkTariffAt (1700 / 1000) tar1700 109 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k110 : checkTariffAt (1700 / 1000) tar1700 110 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k111 : checkTariffAt (1700 / 1000) tar1700 111 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k112 : checkTariffAt (1700 / 1000) tar1700 112 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k113 : checkTariffAt (1700 / 1000) tar1700 113 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k114 : checkTariffAt (1700 / 1000) tar1700 114 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k115 : checkTariffAt (1700 / 1000) tar1700 115 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k116 : checkTariffAt (1700 / 1000) tar1700 116 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k117 : checkTariffAt (1700 / 1000) tar1700 117 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k118 : checkTariffAt (1700 / 1000) tar1700 118 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k119 : checkTariffAt (1700 / 1000) tar1700 119 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k120 : checkTariffAt (1700 / 1000) tar1700 120 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k121 : checkTariffAt (1700 / 1000) tar1700 121 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k122 : checkTariffAt (1700 / 1000) tar1700 122 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k123 : checkTariffAt (1700 / 1000) tar1700 123 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k124 : checkTariffAt (1700 / 1000) tar1700 124 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k125 : checkTariffAt (1700 / 1000) tar1700 125 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k126 : checkTariffAt (1700 / 1000) tar1700 126 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k127 : checkTariffAt (1700 / 1000) tar1700 127 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k128 : checkTariffAt (1700 / 1000) tar1700 128 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k129 : checkTariffAt (1700 / 1000) tar1700 129 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k130 : checkTariffAt (1700 / 1000) tar1700 130 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k131 : checkTariffAt (1700 / 1000) tar1700 131 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k132 : checkTariffAt (1700 / 1000) tar1700 132 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k133 : checkTariffAt (1700 / 1000) tar1700 133 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k134 : checkTariffAt (1700 / 1000) tar1700 134 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k135 : checkTariffAt (1700 / 1000) tar1700 135 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k136 : checkTariffAt (1700 / 1000) tar1700 136 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k137 : checkTariffAt (1700 / 1000) tar1700 137 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k138 : checkTariffAt (1700 / 1000) tar1700 138 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k139 : checkTariffAt (1700 / 1000) tar1700 139 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k140 : checkTariffAt (1700 / 1000) tar1700 140 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k141 : checkTariffAt (1700 / 1000) tar1700 141 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k142 : checkTariffAt (1700 / 1000) tar1700 142 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k143 : checkTariffAt (1700 / 1000) tar1700 143 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1700_k144 : checkTariffAt (1700 / 1000) tar1700 144 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)

theorem tar1700_ok : checkTariffs (1700 / 1000) tar1700 = true :=
  checkTariffs_of_at (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append tar1700_k0
    tar1700_k1)
    tar1700_k2)
    tar1700_k3)
    tar1700_k4)
    tar1700_k5)
    tar1700_k6)
    tar1700_k7)
    tar1700_k8)
    tar1700_k9)
    tar1700_k10)
    tar1700_k11)
    tar1700_k12)
    tar1700_k13)
    tar1700_k14)
    tar1700_k15)
    tar1700_k16)
    tar1700_k17)
    tar1700_k18)
    tar1700_k19)
    tar1700_k20)
    tar1700_k21)
    tar1700_k22)
    tar1700_k23)
    tar1700_k24)
    tar1700_k25)
    tar1700_k26)
    tar1700_k27)
    tar1700_k28)
    tar1700_k29)
    tar1700_k30)
    tar1700_k31)
    tar1700_k32)
    tar1700_k33)
    tar1700_k34)
    tar1700_k35)
    tar1700_k36)
    tar1700_k37)
    tar1700_k38)
    tar1700_k39)
    tar1700_k40)
    tar1700_k41)
    tar1700_k42)
    tar1700_k43)
    tar1700_k44)
    tar1700_k45)
    tar1700_k46)
    tar1700_k47)
    tar1700_k48)
    tar1700_k49)
    tar1700_k50)
    tar1700_k51)
    tar1700_k52)
    tar1700_k53)
    tar1700_k54)
    tar1700_k55)
    tar1700_k56)
    tar1700_k57)
    tar1700_k58)
    tar1700_k59)
    tar1700_k60)
    tar1700_k61)
    tar1700_k62)
    tar1700_k63)
    tar1700_k64)
    tar1700_k65)
    tar1700_k66)
    tar1700_k67)
    tar1700_k68)
    tar1700_k69)
    tar1700_k70)
    tar1700_k71)
    tar1700_k72)
    tar1700_k73)
    tar1700_k74)
    tar1700_k75)
    tar1700_k76)
    tar1700_k77)
    tar1700_k78)
    tar1700_k79)
    tar1700_k80)
    tar1700_k81)
    tar1700_k82)
    tar1700_k83)
    tar1700_k84)
    tar1700_k85)
    tar1700_k86)
    tar1700_k87)
    tar1700_k88)
    tar1700_k89)
    tar1700_k90)
    tar1700_k91)
    tar1700_k92)
    tar1700_k93)
    tar1700_k94)
    tar1700_k95)
    tar1700_k96)
    tar1700_k97)
    tar1700_k98)
    tar1700_k99)
    tar1700_k100)
    tar1700_k101)
    tar1700_k102)
    tar1700_k103)
    tar1700_k104)
    tar1700_k105)
    tar1700_k106)
    tar1700_k107)
    tar1700_k108)
    tar1700_k109)
    tar1700_k110)
    tar1700_k111)
    tar1700_k112)
    tar1700_k113)
    tar1700_k114)
    tar1700_k115)
    tar1700_k116)
    tar1700_k117)
    tar1700_k118)
    tar1700_k119)
    tar1700_k120)
    tar1700_k121)
    tar1700_k122)
    tar1700_k123)
    tar1700_k124)
    tar1700_k125)
    tar1700_k126)
    tar1700_k127)
    tar1700_k128)
    tar1700_k129)
    tar1700_k130)
    tar1700_k131)
    tar1700_k132)
    tar1700_k133)
    tar1700_k134)
    tar1700_k135)
    tar1700_k136)
    tar1700_k137)
    tar1700_k138)
    tar1700_k139)
    tar1700_k140)
    tar1700_k141)
    tar1700_k142)
    tar1700_k143)
    tar1700_k144)

end Selector

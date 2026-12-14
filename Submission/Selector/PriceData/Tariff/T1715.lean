-- Tariff table `tar1715`: the values `tariff (κ/144) (1715/1000)` for `κ ≤ 144`. Each knot is a
-- separate `decide +kernel` check through `checkTariffAt_of_fast`; `tar1715_ok` combines them.
import Submission.Selector.PriceFast

namespace Selector

/-- Tariffs at the knots `κ/144`, `κ ≤ 144`, for `γ = 1715/1000`. -/
def tar1715 : List ℚ := [
  (-71583 / 250000000000000000 : ℚ),
  (343112173889505458878354331 / 85349376000000000000000000000 : ℚ),
  (1596677366699325503075333 / 200037600000000000000000000 : ℚ),
  (1202265422451359630108723 / 101154816000000000000000000 : ℚ),
  (62934424941948459068662541 / 4000752000000000000000000000 : ℚ),
  (1998984063526331005761887323 / 102419251200000000000000000000 : ℚ),
  (7348411986405747765711671 / 316108800000000000000000000 : ℚ),
  (19691640549163039061668747 / 731566080000000000000000000 : ℚ),
  (12214146599515923009050023 / 400075200000000000000000000 : ℚ),
  (23942844123623642940990273 / 702464000000000000000000000 : ℚ),
  (240560717697203941525648163 / 6401203200000000000000000000 : ℚ),
  (10502857686553835442720405517 / 256048128000000000000000000000 : ℚ),
  (210527282411395844159281 / 4741632000000000000000000 : ℚ),
  (122192968640417082231149201 / 2560481280000000000000000000 : ℚ),
  (310841709938007591201404039 / 6096384000000000000000000000 : ℚ),
  (411160391517253476490432981 / 7586611200000000000000000000 : ℚ),
  (3584779775128194592864043 / 62511750000000000000000000 : ℚ),
  (12380131799833409854467748087 / 204838502400000000000000000000 : ℚ),
  (44588241593801518630999 / 702464000000000000000000 : ℚ),
  (17015038131508200404403800707 / 256048128000000000000000000000 : ℚ),
  (222038386885985793400134637 / 3200601600000000000000000000 : ℚ),
  (78292267697635416955573549 / 1083801600000000000000000000 : ℚ),
  (192155074538429880757552133 / 2560481280000000000000000000 : ℚ),
  (15935990183314841606355559409 / 204838502400000000000000000000 : ℚ),
  (5963550319218262152542023 / 74088000000000000000000000 : ℚ),
  (3405708236519209308641386397 / 40967700480000000000000000000 : ℚ),
  (10973485803351874496324273897 / 128024064000000000000000000000 : ℚ),
  (12397235156283691007446969 / 140492800000000000000000000 : ℚ),
  (41476236197350791826275211 / 457228800000000000000000000 : ℚ),
  (31793618917708590071487636259 / 341397504000000000000000000000 : ℚ),
  (90553990308993093528003721 / 948326400000000000000000000 : ℚ),
  (4006373434138013334880201397 / 40967700480000000000000000000 : ℚ),
  (1250783084144371116241039 / 12502350000000000000000000 : ℚ),
  (2154587927893085403969059 / 21073920000000000000000000 : ℚ),
  (1336325393428772230145402753 / 12802406400000000000000000000 : ℚ),
  (34617002260496473807754269 / 325140480000000000000000000 : ℚ),
  (476362261268668366580363 / 4390400000000000000000000 : ℚ),
  (1508706250126808959490145449 / 13655900160000000000000000000 : ℚ),
  (575626738710576508565673449 / 5120962560000000000000000000 : ℚ),
  (240829588424617821270496387 / 2107392000000000000000000000 : ℚ),
  (5160882184099618429587487 / 44452800000000000000000000 : ℚ),
  (8047749979659728982366461677 / 68279500800000000000000000000 : ℚ),
  (1620000303522216351460969 / 13547520000000000000000000 : ℚ),
  (24834864152961431247436641139 / 204838502400000000000000000000 : ℚ),
  (218443443698447899540692313 / 1778112000000000000000000000 : ℚ),
  (2184835675700487065537021 / 17561600000000000000000000 : ℚ),
  (5373466243083087160453091819 / 42674688000000000000000000000 : ℚ),
  (26090887563838268721574622023 / 204838502400000000000000000000 : ℚ),
  (238522966631137620867551 / 1852200000000000000000000 : ℚ),
  (2720023647245804273730645071 / 20901888000000000000000000000 : ℚ),
  (11218103567599784865947857 / 85349376000000000000000000 : ℚ),
  (5033415696855965501057731499 / 37933056000000000000000000000 : ℚ),
  (428551305252924384327572837 / 3200601600000000000000000000 : ℚ),
  (512296830765121736530209131 / 3793305600000000000000000000 : ℚ),
  (5977954707741077921239979 / 43904000000000000000000000 : ℚ),
  (9369166298562959076734085289 / 68279500800000000000000000000 : ℚ),
  (39501053720424622488571303 / 285768000000000000000000000 : ℚ),
  (1055977097366948213328278879 / 7586611200000000000000000000 : ℚ),
  (224208167578710129882500101 / 1600300800000000000000000000 : ℚ),
  (144381075065110064267361264119 / 1024192512000000000000000000000 : ℚ),
  (8403981247961421193976939 / 59270400000000000000000000 : ℚ),
  (146012737376838385535877256003 / 1024192512000000000000000000000 : ℚ),
  (73378624834755003118348297 / 512096256000000000000000000 : ℚ),
  (231165488602974334947449 / 1605632000000000000000000 : ℚ),
  (1004404042004789763900527 / 6945750000000000000000000 : ℚ),
  (29741951466023126765384893357 / 204838502400000000000000000000 : ℚ),
  (14397001525880966979932509 / 98784000000000000000000000 : ℚ),
  (2496347155464564517155638387 / 17069875200000000000000000000 : ℚ),
  (469525861201457275874823401 / 3200601600000000000000000000 : ℚ),
  (558040068551853269833957837 / 3793305600000000000000000000 : ℚ),
  (89910016728320286187137527 / 609638400000000000000000000 : ℚ),
  (1401691447685783820413834611 / 9483264000000000000000000000 : ℚ),
  (10158978555009542171271 / 68600000000000000000000 : ℚ),
  (10127959067578216439698154833 / 68279500800000000000000000000 : ℚ),
  (9507687523795647211686189107 / 64012032000000000000000000000 : ℚ),
  (37600977555877189090015733 / 252887040000000000000000000 : ℚ),
  (297661411228791797899635463 / 2000376000000000000000000000 : ℚ),
  (4356555213822189681133686193 / 29262643200000000000000000000 : ℚ),
  (47072441961809744214155891 / 316108800000000000000000000 : ℚ),
  (3812721630395719036955415289 / 25604812800000000000000000000 : ℚ),
  (496296476625037607044279 / 3333960000000000000000000 : ℚ),
  (41803932932725988754471457 / 280985600000000000000000000 : ℚ),
  (3806210656995498406898556067 / 25604812800000000000000000000 : ℚ),
  (15208193798354204993803395761 / 102419251200000000000000000000 : ℚ),
  (196186057828461858571559 / 1323000000000000000000000 : ℚ),
  (30326356111603658748813926759 / 204838502400000000000000000000 : ℚ),
  (6306203798653929810702210761 / 42674688000000000000000000000 : ℚ),
  (223745158602943179661759733 / 1517322240000000000000000000 : ℚ),
  (5885525169304568434514507 / 40007520000000000000000000 : ℚ),
  (37568417365845999115633015093 / 256048128000000000000000000000 : ℚ),
  (5138581933796137751192957 / 35123200000000000000000000 : ℚ),
  (2133885363772088198882658851 / 14631321600000000000000000000 : ℚ),
  (77534812695187105054379467 / 533433600000000000000000000 : ℚ),
  (45779640763827283462337239 / 316108800000000000000000000 : ℚ),
  (9234372169706024545660034581 / 64012032000000000000000000000 : ℚ),
  (459809338683348565972330349 / 3200601600000000000000000000 : ℚ),
  (41394701078762922313391 / 289406250000000000000000 : ℚ),
  (7290698418826600224982240019 / 51209625600000000000000000000 : ℚ),
  (24676989449257323081712639 / 174182400000000000000000000 : ℚ),
  (198016610357681576211450013 / 1404928000000000000000000000 : ℚ),
  (44867060047374454483428763 / 320060160000000000000000000 : ℚ),
  (71381268971132899970854064257 / 512096256000000000000000000000 : ℚ),
  (3650162968574199897221393 / 26342400000000000000000000 : ℚ),
  (28208475267783829850332087033 / 204838502400000000000000000000 : ℚ),
  (273701263824773141407365463 / 2000376000000000000000000000 : ℚ),
  (147298133941602411624633367 / 1083801600000000000000000000 : ℚ),
  (575949301187536643198764831 / 4267468800000000000000000000 : ℚ),
  (11912215359151158841210163 / 88905600000000000000000000 : ℚ),
  (116769365987973814640547 / 878080000000000000000000 : ℚ),
  (67570710040114984080963596303 / 512096256000000000000000000000 : ℚ),
  (6702699999981303141674377 / 51209625600000000000000000 : ℚ),
  (2461813178491208574177546383 / 18966528000000000000000000000 : ℚ),
  (183863752031513353885417 / 1428840000000000000000000 : ℚ),
  (522485035770220009748441681 / 4096770048000000000000000000 : ℚ),
  (199724470036045028439155129 / 1580544000000000000000000000 : ℚ),
  (20030392160299565375941717 / 160030080000000000000000000 : ℚ),
  (61982811058248279319960783 / 500094000000000000000000000 : ℚ),
  (34474813586469593976086867 / 280985600000000000000000000 : ℚ),
  (345429392765498920909611859 / 2844979200000000000000000000 : ℚ),
  (325457221293686517375216707 / 2709504000000000000000000000 : ℚ),
  (1760211430523580451095647 / 14817600000000000000000000 : ℚ),
  (2227479764112485510948362673 / 18966528000000000000000000000 : ℚ),
  (1485968506769479573471070411 / 12802406400000000000000000000 : ℚ),
  (173995413320373988250396189 / 1517322240000000000000000000 : ℚ),
  (90619176872700452814057589 / 800150400000000000000000000 : ℚ),
  (57257387616738209860772179 / 512096256000000000000000000 : ℚ),
  (553664298654192726837251 / 5017600000000000000000000 : ℚ),
  (4459618216235096861503425139 / 40967700480000000000000000000 : ℚ),
  (111841466203520523526951 / 1041862500000000000000000 : ℚ),
  (4013957675809301456723276639 / 37933056000000000000000000000 : ℚ),
  (44494784555673177344174413 / 426746880000000000000000000 : ℚ),
  (105176871158792189980729732291 / 1024192512000000000000000000000 : ℚ),
  (332900526073371515382911 / 3292800000000000000000000 : ℚ),
  (45488109188052694819947773 / 457228800000000000000000000 : ℚ),
  (1252764759447780768453292289 / 12802406400000000000000000000 : ℚ),
  (84472892135299144595037 / 878080000000000000000000 : ℚ),
  (12606473721121138194489829 / 133358400000000000000000000 : ℚ),
  (1901742825763738269737214373 / 20483850240000000000000000000 : ℚ),
  (320088474997113238250809 / 3512320000000000000000000 : ℚ),
  (91570039249270067893447913699 / 1024192512000000000000000000000 : ℚ),
  (20041117525298169235952651 / 228614400000000000000000000 : ℚ),
  (3258542403090332303235143897 / 37933056000000000000000000000 : ℚ),
  (239332490274126135167073139 / 2844979200000000000000000000 : ℚ),
  (1124289357797049778796762753 / 13655900160000000000000000000 : ℚ),
  (13809015668300185636259 / 171500000000000000000000 : ℚ)]

/-! One kernel check per knot (bounded kernel caches). -/

theorem tar1715_k0 : checkTariffAt (1715 / 1000) tar1715 0 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k1 : checkTariffAt (1715 / 1000) tar1715 1 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k2 : checkTariffAt (1715 / 1000) tar1715 2 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k3 : checkTariffAt (1715 / 1000) tar1715 3 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k4 : checkTariffAt (1715 / 1000) tar1715 4 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k5 : checkTariffAt (1715 / 1000) tar1715 5 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k6 : checkTariffAt (1715 / 1000) tar1715 6 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k7 : checkTariffAt (1715 / 1000) tar1715 7 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k8 : checkTariffAt (1715 / 1000) tar1715 8 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k9 : checkTariffAt (1715 / 1000) tar1715 9 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k10 : checkTariffAt (1715 / 1000) tar1715 10 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k11 : checkTariffAt (1715 / 1000) tar1715 11 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k12 : checkTariffAt (1715 / 1000) tar1715 12 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k13 : checkTariffAt (1715 / 1000) tar1715 13 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k14 : checkTariffAt (1715 / 1000) tar1715 14 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k15 : checkTariffAt (1715 / 1000) tar1715 15 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k16 : checkTariffAt (1715 / 1000) tar1715 16 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k17 : checkTariffAt (1715 / 1000) tar1715 17 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k18 : checkTariffAt (1715 / 1000) tar1715 18 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k19 : checkTariffAt (1715 / 1000) tar1715 19 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k20 : checkTariffAt (1715 / 1000) tar1715 20 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k21 : checkTariffAt (1715 / 1000) tar1715 21 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k22 : checkTariffAt (1715 / 1000) tar1715 22 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k23 : checkTariffAt (1715 / 1000) tar1715 23 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k24 : checkTariffAt (1715 / 1000) tar1715 24 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k25 : checkTariffAt (1715 / 1000) tar1715 25 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k26 : checkTariffAt (1715 / 1000) tar1715 26 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k27 : checkTariffAt (1715 / 1000) tar1715 27 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k28 : checkTariffAt (1715 / 1000) tar1715 28 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k29 : checkTariffAt (1715 / 1000) tar1715 29 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k30 : checkTariffAt (1715 / 1000) tar1715 30 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k31 : checkTariffAt (1715 / 1000) tar1715 31 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k32 : checkTariffAt (1715 / 1000) tar1715 32 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k33 : checkTariffAt (1715 / 1000) tar1715 33 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k34 : checkTariffAt (1715 / 1000) tar1715 34 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k35 : checkTariffAt (1715 / 1000) tar1715 35 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k36 : checkTariffAt (1715 / 1000) tar1715 36 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k37 : checkTariffAt (1715 / 1000) tar1715 37 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k38 : checkTariffAt (1715 / 1000) tar1715 38 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k39 : checkTariffAt (1715 / 1000) tar1715 39 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k40 : checkTariffAt (1715 / 1000) tar1715 40 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k41 : checkTariffAt (1715 / 1000) tar1715 41 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k42 : checkTariffAt (1715 / 1000) tar1715 42 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k43 : checkTariffAt (1715 / 1000) tar1715 43 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k44 : checkTariffAt (1715 / 1000) tar1715 44 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k45 : checkTariffAt (1715 / 1000) tar1715 45 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k46 : checkTariffAt (1715 / 1000) tar1715 46 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k47 : checkTariffAt (1715 / 1000) tar1715 47 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k48 : checkTariffAt (1715 / 1000) tar1715 48 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k49 : checkTariffAt (1715 / 1000) tar1715 49 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k50 : checkTariffAt (1715 / 1000) tar1715 50 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k51 : checkTariffAt (1715 / 1000) tar1715 51 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k52 : checkTariffAt (1715 / 1000) tar1715 52 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k53 : checkTariffAt (1715 / 1000) tar1715 53 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k54 : checkTariffAt (1715 / 1000) tar1715 54 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k55 : checkTariffAt (1715 / 1000) tar1715 55 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k56 : checkTariffAt (1715 / 1000) tar1715 56 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k57 : checkTariffAt (1715 / 1000) tar1715 57 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k58 : checkTariffAt (1715 / 1000) tar1715 58 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k59 : checkTariffAt (1715 / 1000) tar1715 59 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k60 : checkTariffAt (1715 / 1000) tar1715 60 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k61 : checkTariffAt (1715 / 1000) tar1715 61 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k62 : checkTariffAt (1715 / 1000) tar1715 62 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k63 : checkTariffAt (1715 / 1000) tar1715 63 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k64 : checkTariffAt (1715 / 1000) tar1715 64 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k65 : checkTariffAt (1715 / 1000) tar1715 65 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k66 : checkTariffAt (1715 / 1000) tar1715 66 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k67 : checkTariffAt (1715 / 1000) tar1715 67 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k68 : checkTariffAt (1715 / 1000) tar1715 68 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k69 : checkTariffAt (1715 / 1000) tar1715 69 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k70 : checkTariffAt (1715 / 1000) tar1715 70 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k71 : checkTariffAt (1715 / 1000) tar1715 71 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k72 : checkTariffAt (1715 / 1000) tar1715 72 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k73 : checkTariffAt (1715 / 1000) tar1715 73 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k74 : checkTariffAt (1715 / 1000) tar1715 74 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k75 : checkTariffAt (1715 / 1000) tar1715 75 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k76 : checkTariffAt (1715 / 1000) tar1715 76 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k77 : checkTariffAt (1715 / 1000) tar1715 77 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k78 : checkTariffAt (1715 / 1000) tar1715 78 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k79 : checkTariffAt (1715 / 1000) tar1715 79 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k80 : checkTariffAt (1715 / 1000) tar1715 80 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k81 : checkTariffAt (1715 / 1000) tar1715 81 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k82 : checkTariffAt (1715 / 1000) tar1715 82 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k83 : checkTariffAt (1715 / 1000) tar1715 83 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k84 : checkTariffAt (1715 / 1000) tar1715 84 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k85 : checkTariffAt (1715 / 1000) tar1715 85 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k86 : checkTariffAt (1715 / 1000) tar1715 86 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k87 : checkTariffAt (1715 / 1000) tar1715 87 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k88 : checkTariffAt (1715 / 1000) tar1715 88 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k89 : checkTariffAt (1715 / 1000) tar1715 89 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k90 : checkTariffAt (1715 / 1000) tar1715 90 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k91 : checkTariffAt (1715 / 1000) tar1715 91 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k92 : checkTariffAt (1715 / 1000) tar1715 92 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k93 : checkTariffAt (1715 / 1000) tar1715 93 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k94 : checkTariffAt (1715 / 1000) tar1715 94 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k95 : checkTariffAt (1715 / 1000) tar1715 95 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k96 : checkTariffAt (1715 / 1000) tar1715 96 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k97 : checkTariffAt (1715 / 1000) tar1715 97 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k98 : checkTariffAt (1715 / 1000) tar1715 98 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k99 : checkTariffAt (1715 / 1000) tar1715 99 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k100 : checkTariffAt (1715 / 1000) tar1715 100 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k101 : checkTariffAt (1715 / 1000) tar1715 101 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k102 : checkTariffAt (1715 / 1000) tar1715 102 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k103 : checkTariffAt (1715 / 1000) tar1715 103 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k104 : checkTariffAt (1715 / 1000) tar1715 104 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k105 : checkTariffAt (1715 / 1000) tar1715 105 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k106 : checkTariffAt (1715 / 1000) tar1715 106 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k107 : checkTariffAt (1715 / 1000) tar1715 107 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k108 : checkTariffAt (1715 / 1000) tar1715 108 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k109 : checkTariffAt (1715 / 1000) tar1715 109 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k110 : checkTariffAt (1715 / 1000) tar1715 110 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k111 : checkTariffAt (1715 / 1000) tar1715 111 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k112 : checkTariffAt (1715 / 1000) tar1715 112 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k113 : checkTariffAt (1715 / 1000) tar1715 113 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k114 : checkTariffAt (1715 / 1000) tar1715 114 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k115 : checkTariffAt (1715 / 1000) tar1715 115 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k116 : checkTariffAt (1715 / 1000) tar1715 116 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k117 : checkTariffAt (1715 / 1000) tar1715 117 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k118 : checkTariffAt (1715 / 1000) tar1715 118 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k119 : checkTariffAt (1715 / 1000) tar1715 119 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k120 : checkTariffAt (1715 / 1000) tar1715 120 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k121 : checkTariffAt (1715 / 1000) tar1715 121 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k122 : checkTariffAt (1715 / 1000) tar1715 122 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k123 : checkTariffAt (1715 / 1000) tar1715 123 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k124 : checkTariffAt (1715 / 1000) tar1715 124 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k125 : checkTariffAt (1715 / 1000) tar1715 125 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k126 : checkTariffAt (1715 / 1000) tar1715 126 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k127 : checkTariffAt (1715 / 1000) tar1715 127 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k128 : checkTariffAt (1715 / 1000) tar1715 128 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k129 : checkTariffAt (1715 / 1000) tar1715 129 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k130 : checkTariffAt (1715 / 1000) tar1715 130 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k131 : checkTariffAt (1715 / 1000) tar1715 131 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k132 : checkTariffAt (1715 / 1000) tar1715 132 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k133 : checkTariffAt (1715 / 1000) tar1715 133 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k134 : checkTariffAt (1715 / 1000) tar1715 134 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k135 : checkTariffAt (1715 / 1000) tar1715 135 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k136 : checkTariffAt (1715 / 1000) tar1715 136 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k137 : checkTariffAt (1715 / 1000) tar1715 137 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k138 : checkTariffAt (1715 / 1000) tar1715 138 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k139 : checkTariffAt (1715 / 1000) tar1715 139 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k140 : checkTariffAt (1715 / 1000) tar1715 140 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k141 : checkTariffAt (1715 / 1000) tar1715 141 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k142 : checkTariffAt (1715 / 1000) tar1715 142 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k143 : checkTariffAt (1715 / 1000) tar1715 143 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1715_k144 : checkTariffAt (1715 / 1000) tar1715 144 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)

theorem tar1715_ok : checkTariffs (1715 / 1000) tar1715 = true :=
  checkTariffs_of_at (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append tar1715_k0
    tar1715_k1)
    tar1715_k2)
    tar1715_k3)
    tar1715_k4)
    tar1715_k5)
    tar1715_k6)
    tar1715_k7)
    tar1715_k8)
    tar1715_k9)
    tar1715_k10)
    tar1715_k11)
    tar1715_k12)
    tar1715_k13)
    tar1715_k14)
    tar1715_k15)
    tar1715_k16)
    tar1715_k17)
    tar1715_k18)
    tar1715_k19)
    tar1715_k20)
    tar1715_k21)
    tar1715_k22)
    tar1715_k23)
    tar1715_k24)
    tar1715_k25)
    tar1715_k26)
    tar1715_k27)
    tar1715_k28)
    tar1715_k29)
    tar1715_k30)
    tar1715_k31)
    tar1715_k32)
    tar1715_k33)
    tar1715_k34)
    tar1715_k35)
    tar1715_k36)
    tar1715_k37)
    tar1715_k38)
    tar1715_k39)
    tar1715_k40)
    tar1715_k41)
    tar1715_k42)
    tar1715_k43)
    tar1715_k44)
    tar1715_k45)
    tar1715_k46)
    tar1715_k47)
    tar1715_k48)
    tar1715_k49)
    tar1715_k50)
    tar1715_k51)
    tar1715_k52)
    tar1715_k53)
    tar1715_k54)
    tar1715_k55)
    tar1715_k56)
    tar1715_k57)
    tar1715_k58)
    tar1715_k59)
    tar1715_k60)
    tar1715_k61)
    tar1715_k62)
    tar1715_k63)
    tar1715_k64)
    tar1715_k65)
    tar1715_k66)
    tar1715_k67)
    tar1715_k68)
    tar1715_k69)
    tar1715_k70)
    tar1715_k71)
    tar1715_k72)
    tar1715_k73)
    tar1715_k74)
    tar1715_k75)
    tar1715_k76)
    tar1715_k77)
    tar1715_k78)
    tar1715_k79)
    tar1715_k80)
    tar1715_k81)
    tar1715_k82)
    tar1715_k83)
    tar1715_k84)
    tar1715_k85)
    tar1715_k86)
    tar1715_k87)
    tar1715_k88)
    tar1715_k89)
    tar1715_k90)
    tar1715_k91)
    tar1715_k92)
    tar1715_k93)
    tar1715_k94)
    tar1715_k95)
    tar1715_k96)
    tar1715_k97)
    tar1715_k98)
    tar1715_k99)
    tar1715_k100)
    tar1715_k101)
    tar1715_k102)
    tar1715_k103)
    tar1715_k104)
    tar1715_k105)
    tar1715_k106)
    tar1715_k107)
    tar1715_k108)
    tar1715_k109)
    tar1715_k110)
    tar1715_k111)
    tar1715_k112)
    tar1715_k113)
    tar1715_k114)
    tar1715_k115)
    tar1715_k116)
    tar1715_k117)
    tar1715_k118)
    tar1715_k119)
    tar1715_k120)
    tar1715_k121)
    tar1715_k122)
    tar1715_k123)
    tar1715_k124)
    tar1715_k125)
    tar1715_k126)
    tar1715_k127)
    tar1715_k128)
    tar1715_k129)
    tar1715_k130)
    tar1715_k131)
    tar1715_k132)
    tar1715_k133)
    tar1715_k134)
    tar1715_k135)
    tar1715_k136)
    tar1715_k137)
    tar1715_k138)
    tar1715_k139)
    tar1715_k140)
    tar1715_k141)
    tar1715_k142)
    tar1715_k143)
    tar1715_k144)

end Selector

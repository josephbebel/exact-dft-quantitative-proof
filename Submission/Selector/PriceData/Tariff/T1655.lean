-- Tariff table `tar1655`: the values `tariff (κ/144) (1655/1000)` for `κ ≤ 144`. Each knot is a
-- separate `decide +kernel` check through `checkTariffAt_of_fast`; `tar1655_ok` combines them.
import Submission.Selector.PriceFast

namespace Selector

/-- Tariffs at the knots `κ/144`, `κ ≤ 144`, for `γ = 1655/1000`. -/
def tar1655 : List ℚ := [
  (-71583 / 250000000000000000 : ℚ),
  (823252758687378537267871631 / 197672140800000000000000000000 : ℚ),
  (13617765611583151502472479 / 1647267840000000000000000000 : ℚ),
  (18019554514728423837124993 / 1464238080000000000000000000 : ℚ),
  (251467258433141969256793801 / 15443136000000000000000000000 : ℚ),
  (443617875911219179312925951 / 21963571200000000000000000000 : ℚ),
  (458525011616858742977371 / 19065600000000000000000000 : ℚ),
  (458589118486070405097224357 / 16472678400000000000000000000 : ℚ),
  (1218714463297254777621889 / 38607840000000000000000000 : ℚ),
  (47765745770074040533362633 / 1355776000000000000000000000 : ℚ),
  (479772914915231808933342059 / 12354508800000000000000000000 : ℚ),
  (1745040955392191858943524173 / 41181696000000000000000000000 : ℚ),
  (524522744759068089819337 / 11439360000000000000000000 : ℚ),
  (1947811010424217419930232927 / 39534428160000000000000000000 : ℚ),
  (120394946249812532239961917 / 2287872000000000000000000000 : ℚ),
  (409369638977426809986056989 / 7321190400000000000000000000 : ℚ),
  (7136016632895584407802167 / 120649500000000000000000000 : ℚ),
  (2463631410017435521755499607 / 39534428160000000000000000000 : ℚ),
  (88700476824904256371301 / 1355776000000000000000000 : ℚ),
  (22557992831749592078128945801 / 329453568000000000000000000000 : ℚ),
  (220702902619786580851724269 / 3088627200000000000000000000 : ℚ),
  (680700529867131725899139501 / 9151488000000000000000000000 : ℚ),
  (159054853849446239485365119 / 2059084800000000000000000000 : ℚ),
  (15823424083260082134583374859 / 197672140800000000000000000000 : ℚ),
  (986547671733880182204517 / 11916000000000000000000000 : ℚ),
  (1689595747225944043057368337 / 19767214080000000000000000000 : ℚ),
  (907000500288848071136536067 / 10295424000000000000000000000 : ℚ),
  (6145760976985799094012669 / 67788800000000000000000000 : ℚ),
  (95916081729965250131022943 / 1029542400000000000000000000 : ℚ),
  (23623748829803998632705148837 / 247090176000000000000000000000 : ℚ),
  (11209732587628356921535481 / 114393600000000000000000000 : ℚ),
  (99150951907423687742668772297 / 988360704000000000000000000000 : ℚ),
  (247538622545601068656813 / 2412990000000000000000000 : ℚ),
  (383610878632601186656000067 / 3660595200000000000000000000 : ℚ),
  (489354419941631289500786251 / 4575744000000000000000000000 : ℚ),
  (3592297636209798905435245351 / 32945356800000000000000000000 : ℚ),
  (2352973325789898689410111 / 21184000000000000000000000 : ℚ),
  (82766671984187167524927529 / 732119040000000000000000000 : ℚ),
  (568166277271996628196140129 / 4941803520000000000000000000 : ℚ),
  (4276864797206048784490395833 / 36605952000000000000000000000 : ℚ),
  (5725662909838200118675063 / 48259800000000000000000000 : ℚ),
  (118992228740233118617399843519 / 988360704000000000000000000000 : ℚ),
  (27932315925244789197597607 / 228787200000000000000000000 : ℚ),
  (8152533881835938979940387501 / 65890713600000000000000000000 : ℚ),
  (322535802087801677966285347 / 2573856000000000000000000000 : ℚ),
  (34393727921120914848459477 / 271155200000000000000000000 : ℚ),
  (3870315498317503592982757 / 30162375000000000000000000 : ℚ),
  (356183755749455167392938971 / 2745446400000000000000000000 : ℚ),
  (39055395410432840194387 / 297900000000000000000000 : ℚ),
  (14541517965164191479641767447 / 109817856000000000000000000000 : ℚ),
  (330295473152760832198769329 / 2470901760000000000000000000 : ℚ),
  (329161367854192574961581987 / 2440396800000000000000000000 : ℚ),
  (210078910490490384075813671 / 1544313600000000000000000000 : ℚ),
  (27107797297512947359407656759 / 197672140800000000000000000000 : ℚ),
  (4683681768133304736130917 / 33894400000000000000000000 : ℚ),
  (27512476656894420846453629087 / 197672140800000000000000000000 : ℚ),
  (54100788278386228508460893 / 386078400000000000000000000 : ℚ),
  (8259758865363880663630949 / 58569523200000000000000000 : ℚ),
  (3505474793702339184152048921 / 24709017600000000000000000000 : ℚ),
  (70502536972511219349832143499 / 494180352000000000000000000000 : ℚ),
  (5468443440112487860829653 / 38131200000000000000000000 : ℚ),
  (9495354097939784656047064409 / 65890713600000000000000000000 : ℚ),
  (23845038184114676547634409 / 164726784000000000000000000 : ℚ),
  (1576539834365510084338919 / 10846208000000000000000000 : ℚ),
  (2933890577358801903474997 / 20108250000000000000000000 : ℚ),
  (7235190588531700270538262733 / 49418035200000000000000000000 : ℚ),
  (336005213328594235736481481 / 2287872000000000000000000000 : ℚ),
  (14555830661682159379351653481 / 98836070400000000000000000000 : ℚ),
  (227994333131261094385027243 / 1544313600000000000000000000 : ℚ),
  (1353970852937141945023798943 / 9151488000000000000000000000 : ℚ),
  (1220801213135459255703403433 / 8236339200000000000000000000 : ℚ),
  (73359328852908591781924148419 / 494180352000000000000000000000 : ℚ),
  (19678175692768689183593 / 132400000000000000000000 : ℚ),
  (14703096330545726450650600423 / 98836070400000000000000000000 : ℚ),
  (227039465298553643826243569 / 1525248000000000000000000000 : ℚ),
  (43605640190598743756430239 / 292847616000000000000000000 : ℚ),
  (2299590025552065920136654973 / 15443136000000000000000000000 : ℚ),
  (4904538822074914682841156887 / 32945356800000000000000000000 : ℚ),
  (27232714633850474013439793 / 183029760000000000000000000 : ℚ),
  (130609475587997552456927711 / 878542848000000000000000000 : ℚ),
  (7166678903417051077543913 / 48259800000000000000000000 : ℚ),
  (10052870219094224481463357 / 67788800000000000000000000 : ℚ),
  (9032584528869991460580049 / 61009920000000000000000000 : ℚ),
  (9736337803751250557511725839 / 65890713600000000000000000000 : ℚ),
  (8433035866889751066488957 / 57196800000000000000000000 : ℚ),
  (323025926423262778432013959 / 2196357120000000000000000000 : ℚ),
  (18120238509986229358152520343 / 123545088000000000000000000000 : ℚ),
  (214109634505866955588513759 / 1464238080000000000000000000 : ℚ),
  (3751259703941422028073797 / 25738560000000000000000000 : ℚ),
  (28707087256740836525243328677 / 197672140800000000000000000000 : ℚ),
  (4903484719715207837309879 / 33894400000000000000000000 : ℚ),
  (142399327151878736031757376491 / 988360704000000000000000000000 : ℚ),
  (1230703076241880196443019 / 8579520000000000000000000 : ℚ),
  (522663095557925125891518389 / 3660595200000000000000000000 : ℚ),
  (17553233845660737038674990369 / 123545088000000000000000000000 : ℚ),
  (27939583648906578066162133493 / 197672140800000000000000000000 : ℚ),
  (157036219552505024387479 / 1117125000000000000000000 : ℚ),
  (13813932422733719260899772621 / 98836070400000000000000000000 : ℚ),
  (68654759034756787291912159 / 494180352000000000000000000 : ℚ),
  (93584770213326393616796991 / 677888000000000000000000000 : ℚ),
  (42359678407728425663480693 / 308862720000000000000000000 : ℚ),
  (67311530526372944085607476977 / 494180352000000000000000000000 : ℚ),
  (12376229606147211379177063 / 91514880000000000000000000 : ℚ),
  (26534408081858096844093443381 / 197672140800000000000000000000 : ℚ),
  (2678421132425503528782617 / 20108250000000000000000000 : ℚ),
  (80615331150699236562272219 / 610099200000000000000000000 : ℚ),
  (269820195148745049545773403 / 2059084800000000000000000000 : ℚ),
  (4280024545888187356333966123 / 32945356800000000000000000000 : ℚ),
  (545517715471905558482697 / 4236800000000000000000000 : ℚ),
  (42029003136182870466741400129 / 329453568000000000000000000000 : ℚ),
  (624435261090875319158711873 / 4941803520000000000000000000 : ℚ),
  (572494932422283310435725437 / 4575744000000000000000000000 : ℚ),
  (298835380684315190294407 / 2412990000000000000000000 : ℚ),
  (807464355824351429926413151 / 6589071360000000000000000000 : ℚ),
  (184890972062479137912539929 / 1525248000000000000000000000 : ℚ),
  (2632721337644621055478081243 / 21963571200000000000000000000 : ℚ),
  (365966817086110906112931761 / 3088627200000000000000000000 : ℚ),
  (1984233700077369694657897 / 16947200000000000000000000 : ℚ),
  (1428827975813982359870173769 / 12354508800000000000000000000 : ℚ),
  (112866960011060712662313477419 / 988360704000000000000000000000 : ℚ),
  (805867087058250867121741 / 7149600000000000000000000 : ℚ),
  (9159578800871041598011052881 / 82363392000000000000000000000 : ℚ),
  (56459888567140693077871463 / 514771200000000000000000000 : ℚ),
  (158322330772423990276881779 / 1464238080000000000000000000 : ℚ),
  (1645454552857921672500961843 / 15443136000000000000000000000 : ℚ),
  (829823381812668262097575843 / 7906885632000000000000000000 : ℚ),
  (17511050730360384872110539 / 169472000000000000000000000 : ℚ),
  (10049904552887636154403650887 / 98836070400000000000000000000 : ℚ),
  (241338116818601726325653 / 2412990000000000000000000 : ℚ),
  (1199802028123148814095035639 / 12201984000000000000000000000 : ℚ),
  (1193687919969818801235455339 / 12354508800000000000000000000 : ℚ),
  (31261890629968023097412486677 / 329453568000000000000000000000 : ℚ),
  (2130931678641279897593387 / 22878720000000000000000000 : ℚ),
  (6020475393444972184813107239 / 65890713600000000000000000000 : ℚ),
  (922277963579236600563988963 / 10295424000000000000000000000 : ℚ),
  (11900037421432059923247159 / 135577600000000000000000000 : ℚ),
  (33181741122975690639861091 / 386078400000000000000000000 : ℚ),
  (277069991256614887312972373 / 3294535680000000000000000000 : ℚ),
  (1003442599031506135596187 / 12201984000000000000000000 : ℚ),
  (15883834411812360502538934599 / 197672140800000000000000000000 : ℚ),
  (40386622529256067452429673 / 514771200000000000000000000 : ℚ),
  (466966859721891957094816643 / 6100992000000000000000000000 : ℚ),
  (921730864392782727208648649 / 12354508800000000000000000000 : ℚ),
  (114899481237531643122367699 / 1581377126400000000000000000 : ℚ),
  (116996768667108416127 / 1655000000000000000000 : ℚ)]

/-! One kernel check per knot (bounded kernel caches). -/

theorem tar1655_k0 : checkTariffAt (1655 / 1000) tar1655 0 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k1 : checkTariffAt (1655 / 1000) tar1655 1 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k2 : checkTariffAt (1655 / 1000) tar1655 2 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k3 : checkTariffAt (1655 / 1000) tar1655 3 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k4 : checkTariffAt (1655 / 1000) tar1655 4 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k5 : checkTariffAt (1655 / 1000) tar1655 5 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k6 : checkTariffAt (1655 / 1000) tar1655 6 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k7 : checkTariffAt (1655 / 1000) tar1655 7 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k8 : checkTariffAt (1655 / 1000) tar1655 8 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k9 : checkTariffAt (1655 / 1000) tar1655 9 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k10 : checkTariffAt (1655 / 1000) tar1655 10 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k11 : checkTariffAt (1655 / 1000) tar1655 11 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k12 : checkTariffAt (1655 / 1000) tar1655 12 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k13 : checkTariffAt (1655 / 1000) tar1655 13 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k14 : checkTariffAt (1655 / 1000) tar1655 14 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k15 : checkTariffAt (1655 / 1000) tar1655 15 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k16 : checkTariffAt (1655 / 1000) tar1655 16 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k17 : checkTariffAt (1655 / 1000) tar1655 17 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k18 : checkTariffAt (1655 / 1000) tar1655 18 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k19 : checkTariffAt (1655 / 1000) tar1655 19 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k20 : checkTariffAt (1655 / 1000) tar1655 20 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k21 : checkTariffAt (1655 / 1000) tar1655 21 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k22 : checkTariffAt (1655 / 1000) tar1655 22 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k23 : checkTariffAt (1655 / 1000) tar1655 23 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k24 : checkTariffAt (1655 / 1000) tar1655 24 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k25 : checkTariffAt (1655 / 1000) tar1655 25 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k26 : checkTariffAt (1655 / 1000) tar1655 26 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k27 : checkTariffAt (1655 / 1000) tar1655 27 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k28 : checkTariffAt (1655 / 1000) tar1655 28 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k29 : checkTariffAt (1655 / 1000) tar1655 29 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k30 : checkTariffAt (1655 / 1000) tar1655 30 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k31 : checkTariffAt (1655 / 1000) tar1655 31 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k32 : checkTariffAt (1655 / 1000) tar1655 32 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k33 : checkTariffAt (1655 / 1000) tar1655 33 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k34 : checkTariffAt (1655 / 1000) tar1655 34 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k35 : checkTariffAt (1655 / 1000) tar1655 35 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k36 : checkTariffAt (1655 / 1000) tar1655 36 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k37 : checkTariffAt (1655 / 1000) tar1655 37 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k38 : checkTariffAt (1655 / 1000) tar1655 38 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k39 : checkTariffAt (1655 / 1000) tar1655 39 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k40 : checkTariffAt (1655 / 1000) tar1655 40 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k41 : checkTariffAt (1655 / 1000) tar1655 41 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k42 : checkTariffAt (1655 / 1000) tar1655 42 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k43 : checkTariffAt (1655 / 1000) tar1655 43 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k44 : checkTariffAt (1655 / 1000) tar1655 44 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k45 : checkTariffAt (1655 / 1000) tar1655 45 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k46 : checkTariffAt (1655 / 1000) tar1655 46 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k47 : checkTariffAt (1655 / 1000) tar1655 47 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k48 : checkTariffAt (1655 / 1000) tar1655 48 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k49 : checkTariffAt (1655 / 1000) tar1655 49 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k50 : checkTariffAt (1655 / 1000) tar1655 50 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k51 : checkTariffAt (1655 / 1000) tar1655 51 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k52 : checkTariffAt (1655 / 1000) tar1655 52 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k53 : checkTariffAt (1655 / 1000) tar1655 53 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k54 : checkTariffAt (1655 / 1000) tar1655 54 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k55 : checkTariffAt (1655 / 1000) tar1655 55 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k56 : checkTariffAt (1655 / 1000) tar1655 56 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k57 : checkTariffAt (1655 / 1000) tar1655 57 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k58 : checkTariffAt (1655 / 1000) tar1655 58 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k59 : checkTariffAt (1655 / 1000) tar1655 59 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k60 : checkTariffAt (1655 / 1000) tar1655 60 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k61 : checkTariffAt (1655 / 1000) tar1655 61 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k62 : checkTariffAt (1655 / 1000) tar1655 62 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k63 : checkTariffAt (1655 / 1000) tar1655 63 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k64 : checkTariffAt (1655 / 1000) tar1655 64 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k65 : checkTariffAt (1655 / 1000) tar1655 65 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k66 : checkTariffAt (1655 / 1000) tar1655 66 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k67 : checkTariffAt (1655 / 1000) tar1655 67 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k68 : checkTariffAt (1655 / 1000) tar1655 68 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k69 : checkTariffAt (1655 / 1000) tar1655 69 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k70 : checkTariffAt (1655 / 1000) tar1655 70 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k71 : checkTariffAt (1655 / 1000) tar1655 71 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k72 : checkTariffAt (1655 / 1000) tar1655 72 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k73 : checkTariffAt (1655 / 1000) tar1655 73 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k74 : checkTariffAt (1655 / 1000) tar1655 74 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k75 : checkTariffAt (1655 / 1000) tar1655 75 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k76 : checkTariffAt (1655 / 1000) tar1655 76 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k77 : checkTariffAt (1655 / 1000) tar1655 77 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k78 : checkTariffAt (1655 / 1000) tar1655 78 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k79 : checkTariffAt (1655 / 1000) tar1655 79 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k80 : checkTariffAt (1655 / 1000) tar1655 80 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k81 : checkTariffAt (1655 / 1000) tar1655 81 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k82 : checkTariffAt (1655 / 1000) tar1655 82 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k83 : checkTariffAt (1655 / 1000) tar1655 83 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k84 : checkTariffAt (1655 / 1000) tar1655 84 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k85 : checkTariffAt (1655 / 1000) tar1655 85 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k86 : checkTariffAt (1655 / 1000) tar1655 86 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k87 : checkTariffAt (1655 / 1000) tar1655 87 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k88 : checkTariffAt (1655 / 1000) tar1655 88 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k89 : checkTariffAt (1655 / 1000) tar1655 89 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k90 : checkTariffAt (1655 / 1000) tar1655 90 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k91 : checkTariffAt (1655 / 1000) tar1655 91 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k92 : checkTariffAt (1655 / 1000) tar1655 92 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k93 : checkTariffAt (1655 / 1000) tar1655 93 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k94 : checkTariffAt (1655 / 1000) tar1655 94 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k95 : checkTariffAt (1655 / 1000) tar1655 95 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k96 : checkTariffAt (1655 / 1000) tar1655 96 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k97 : checkTariffAt (1655 / 1000) tar1655 97 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k98 : checkTariffAt (1655 / 1000) tar1655 98 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k99 : checkTariffAt (1655 / 1000) tar1655 99 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k100 : checkTariffAt (1655 / 1000) tar1655 100 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k101 : checkTariffAt (1655 / 1000) tar1655 101 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k102 : checkTariffAt (1655 / 1000) tar1655 102 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k103 : checkTariffAt (1655 / 1000) tar1655 103 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k104 : checkTariffAt (1655 / 1000) tar1655 104 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k105 : checkTariffAt (1655 / 1000) tar1655 105 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k106 : checkTariffAt (1655 / 1000) tar1655 106 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k107 : checkTariffAt (1655 / 1000) tar1655 107 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k108 : checkTariffAt (1655 / 1000) tar1655 108 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k109 : checkTariffAt (1655 / 1000) tar1655 109 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k110 : checkTariffAt (1655 / 1000) tar1655 110 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k111 : checkTariffAt (1655 / 1000) tar1655 111 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k112 : checkTariffAt (1655 / 1000) tar1655 112 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k113 : checkTariffAt (1655 / 1000) tar1655 113 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k114 : checkTariffAt (1655 / 1000) tar1655 114 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k115 : checkTariffAt (1655 / 1000) tar1655 115 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k116 : checkTariffAt (1655 / 1000) tar1655 116 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k117 : checkTariffAt (1655 / 1000) tar1655 117 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k118 : checkTariffAt (1655 / 1000) tar1655 118 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k119 : checkTariffAt (1655 / 1000) tar1655 119 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k120 : checkTariffAt (1655 / 1000) tar1655 120 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k121 : checkTariffAt (1655 / 1000) tar1655 121 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k122 : checkTariffAt (1655 / 1000) tar1655 122 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k123 : checkTariffAt (1655 / 1000) tar1655 123 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k124 : checkTariffAt (1655 / 1000) tar1655 124 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k125 : checkTariffAt (1655 / 1000) tar1655 125 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k126 : checkTariffAt (1655 / 1000) tar1655 126 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k127 : checkTariffAt (1655 / 1000) tar1655 127 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k128 : checkTariffAt (1655 / 1000) tar1655 128 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k129 : checkTariffAt (1655 / 1000) tar1655 129 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k130 : checkTariffAt (1655 / 1000) tar1655 130 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k131 : checkTariffAt (1655 / 1000) tar1655 131 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k132 : checkTariffAt (1655 / 1000) tar1655 132 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k133 : checkTariffAt (1655 / 1000) tar1655 133 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k134 : checkTariffAt (1655 / 1000) tar1655 134 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k135 : checkTariffAt (1655 / 1000) tar1655 135 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k136 : checkTariffAt (1655 / 1000) tar1655 136 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k137 : checkTariffAt (1655 / 1000) tar1655 137 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k138 : checkTariffAt (1655 / 1000) tar1655 138 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k139 : checkTariffAt (1655 / 1000) tar1655 139 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k140 : checkTariffAt (1655 / 1000) tar1655 140 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k141 : checkTariffAt (1655 / 1000) tar1655 141 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k142 : checkTariffAt (1655 / 1000) tar1655 142 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k143 : checkTariffAt (1655 / 1000) tar1655 143 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1655_k144 : checkTariffAt (1655 / 1000) tar1655 144 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)

theorem tar1655_ok : checkTariffs (1655 / 1000) tar1655 = true :=
  checkTariffs_of_at (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append tar1655_k0
    tar1655_k1)
    tar1655_k2)
    tar1655_k3)
    tar1655_k4)
    tar1655_k5)
    tar1655_k6)
    tar1655_k7)
    tar1655_k8)
    tar1655_k9)
    tar1655_k10)
    tar1655_k11)
    tar1655_k12)
    tar1655_k13)
    tar1655_k14)
    tar1655_k15)
    tar1655_k16)
    tar1655_k17)
    tar1655_k18)
    tar1655_k19)
    tar1655_k20)
    tar1655_k21)
    tar1655_k22)
    tar1655_k23)
    tar1655_k24)
    tar1655_k25)
    tar1655_k26)
    tar1655_k27)
    tar1655_k28)
    tar1655_k29)
    tar1655_k30)
    tar1655_k31)
    tar1655_k32)
    tar1655_k33)
    tar1655_k34)
    tar1655_k35)
    tar1655_k36)
    tar1655_k37)
    tar1655_k38)
    tar1655_k39)
    tar1655_k40)
    tar1655_k41)
    tar1655_k42)
    tar1655_k43)
    tar1655_k44)
    tar1655_k45)
    tar1655_k46)
    tar1655_k47)
    tar1655_k48)
    tar1655_k49)
    tar1655_k50)
    tar1655_k51)
    tar1655_k52)
    tar1655_k53)
    tar1655_k54)
    tar1655_k55)
    tar1655_k56)
    tar1655_k57)
    tar1655_k58)
    tar1655_k59)
    tar1655_k60)
    tar1655_k61)
    tar1655_k62)
    tar1655_k63)
    tar1655_k64)
    tar1655_k65)
    tar1655_k66)
    tar1655_k67)
    tar1655_k68)
    tar1655_k69)
    tar1655_k70)
    tar1655_k71)
    tar1655_k72)
    tar1655_k73)
    tar1655_k74)
    tar1655_k75)
    tar1655_k76)
    tar1655_k77)
    tar1655_k78)
    tar1655_k79)
    tar1655_k80)
    tar1655_k81)
    tar1655_k82)
    tar1655_k83)
    tar1655_k84)
    tar1655_k85)
    tar1655_k86)
    tar1655_k87)
    tar1655_k88)
    tar1655_k89)
    tar1655_k90)
    tar1655_k91)
    tar1655_k92)
    tar1655_k93)
    tar1655_k94)
    tar1655_k95)
    tar1655_k96)
    tar1655_k97)
    tar1655_k98)
    tar1655_k99)
    tar1655_k100)
    tar1655_k101)
    tar1655_k102)
    tar1655_k103)
    tar1655_k104)
    tar1655_k105)
    tar1655_k106)
    tar1655_k107)
    tar1655_k108)
    tar1655_k109)
    tar1655_k110)
    tar1655_k111)
    tar1655_k112)
    tar1655_k113)
    tar1655_k114)
    tar1655_k115)
    tar1655_k116)
    tar1655_k117)
    tar1655_k118)
    tar1655_k119)
    tar1655_k120)
    tar1655_k121)
    tar1655_k122)
    tar1655_k123)
    tar1655_k124)
    tar1655_k125)
    tar1655_k126)
    tar1655_k127)
    tar1655_k128)
    tar1655_k129)
    tar1655_k130)
    tar1655_k131)
    tar1655_k132)
    tar1655_k133)
    tar1655_k134)
    tar1655_k135)
    tar1655_k136)
    tar1655_k137)
    tar1655_k138)
    tar1655_k139)
    tar1655_k140)
    tar1655_k141)
    tar1655_k142)
    tar1655_k143)
    tar1655_k144)

end Selector

-- Tariff table `tar1686`: the values `tariff (κ/144) (1686/1000)` for `κ ≤ 144`. Each knot is a
-- separate `decide +kernel` check through `checkTariffAt_of_fast`; `tar1686_ok` combines them.
import Submission.Selector.PriceFast

namespace Selector

/-- Tariffs at the knots `κ/144`, `κ ≤ 144`, for `γ = 1686/1000`. -/
def tar1686 : List ℚ := [
  (-71583 / 250000000000000000 : ℚ),
  (381188203354787754657177461 / 93229056000000000000000000000 : ℚ),
  (6306276506814353305711259 / 776908800000000000000000000 : ℚ),
  (25037689651651915861709221 / 2071756800000000000000000000 : ℚ),
  (104837245301412162889301767 / 6555168000000000000000000000 : ℚ),
  (554917033969019153262075661 / 27968716800000000000000000000 : ℚ),
  (3671356459371793124273279 / 155381760000000000000000000 : ℚ),
  (2295264526767026107794644879 / 83906150400000000000000000000 : ℚ),
  (10167779305276118065048777 / 327758400000000000000000000 : ℚ),
  (119571948643602317666170163 / 3452928000000000000000000000 : ℚ),
  (133467111068239973641858741 / 3496089600000000000000000000 : ℚ),
  (8739486702383824887836696423 / 209765376000000000000000000000 : ℚ),
  (875777148582462944048837 / 19422720000000000000000000 : ℚ),
  (813181198991629078956155827 / 16781230080000000000000000000 : ℚ),
  (1809770410820220989625083243 / 34960896000000000000000000000 : ℚ),
  (1780862290164909153861187 / 32371200000000000000000000 : ℚ),
  (5961369186924910332487003 / 102424500000000000000000000 : ℚ),
  (3430756527342254620004027449 / 55937433600000000000000000000 : ℚ),
  (5559412754497564587148111 / 86323200000000000000000000 : ℚ),
  (9427346927594303057914376939 / 139843584000000000000000000000 : ℚ),
  (61501287296653119131433599 / 874022400000000000000000000 : ℚ),
  (1138316294083074089953847731 / 15538176000000000000000000000 : ℚ),
  (532064541624773064156740827 / 6992179200000000000000000000 : ℚ),
  (1102956138408637822152476621 / 13984358400000000000000000000 : ℚ),
  (2476059492838198199848001 / 30348000000000000000000000 : ℚ),
  (471267116885758359766604353 / 5593743360000000000000000000 : ℚ),
  (9109180871127681332996804933 / 104882688000000000000000000000 : ℚ),
  (20578433882125195006085687 / 230195200000000000000000000 : ℚ),
  (240922084638078420799140241 / 2622067200000000000000000000 : ℚ),
  (8792627247586457989719276739 / 93229056000000000000000000000 : ℚ),
  (4173060849612157334876191 / 43161600000000000000000000 : ℚ),
  (20766805632908008621871285219 / 209765376000000000000000000000 : ℚ),
  (1037141012906251894456381 / 10242450000000000000000000 : ℚ),
  (128608301625344731818002897 / 1243054080000000000000000000 : ℚ),
  (3692144003863879627998673193 / 34960896000000000000000000000 : ℚ),
  (602435682935128240453490699 / 5593743360000000000000000000 : ℚ),
  (5920299691644583432717673 / 53952000000000000000000000 : ℚ),
  (1249774856695343799584464729 / 11187486720000000000000000000 : ℚ),
  (47673705331882381865507009 / 419530752000000000000000000 : ℚ),
  (299122261246755288919500523 / 2589696000000000000000000000 : ℚ),
  (38452323214923685667568893 / 327758400000000000000000000 : ℚ),
  (99914646801622220410363848433 / 839061504000000000000000000000 : ℚ),
  (93838839800724221254551239 / 776908800000000000000000000 : ℚ),
  (760978433779385918013133099 / 6215270400000000000000000000 : ℚ),
  (1626145568239994020860231587 / 13110336000000000000000000000 : ℚ),
  (8672418058259265200187299 / 69058560000000000000000000 : ℚ),
  (3331938460932116661794923027 / 26220672000000000000000000000 : ℚ),
  (4313201097186838329096006337 / 33562460160000000000000000000 : ℚ),
  (197110334119332732906769 / 1517400000000000000000000 : ℚ),
  (3058739005668555438601612243 / 23307264000000000000000000000 : ℚ),
  (111191717330130603376212059 / 839061504000000000000000000 : ℚ),
  (4156508950337181382566877247 / 31076352000000000000000000000 : ℚ),
  (88450744212096443471548163 / 655516800000000000000000000 : ℚ),
  (4566625156076050568240549861 / 33562460160000000000000000000 : ℚ),
  (19731147571972822381511889 / 143872000000000000000000000 : ℚ),
  (289841272571821577116976587 / 2097653760000000000000000000 : ℚ),
  (76015160395290355318855087 / 546264000000000000000000000 : ℚ),
  (870671673541011128391776999 / 6215270400000000000000000000 : ℚ),
  (2957024296480687048922811547 / 20976537600000000000000000000 : ℚ),
  (11898047108452058809556818943 / 83906150400000000000000000000 : ℚ),
  (13847161250435761933511713 / 97113600000000000000000000 : ℚ),
  (120258280394808770668653138539 / 839061504000000000000000000000 : ℚ),
  (60418598657355291181945193 / 419530752000000000000000000 : ℚ),
  (3995935177034595634067029 / 27623424000000000000000000 : ℚ),
  (826528529061046576430281 / 5690250000000000000000000 : ℚ),
  (453102548749813080559324343 / 3107635200000000000000000000 : ℚ),
  (568333966432656212717139647 / 3884544000000000000000000000 : ℚ),
  (3078606303564266960407164503 / 20976537600000000000000000000 : ℚ),
  (192953674758116777852395553 / 1311033600000000000000000000 : ℚ),
  (2292569540183053119712408117 / 15538176000000000000000000000 : ℚ),
  (3101744578653074439055177861 / 20976537600000000000000000000 : ℚ),
  (13811528714326755211310456563 / 93229056000000000000000000000 : ℚ),
  (100068323373585925444961 / 674400000000000000000000 : ℚ),
  (12466184912049031081312993871 / 83906150400000000000000000000 : ℚ),
  (7799163572381071734449646113 / 52441344000000000000000000000 : ℚ),
  (185000944569974535777455203 / 1243054080000000000000000000 : ℚ),
  (30500302697385458232858457 / 204849000000000000000000000 : ℚ),
  (2776616766598758271345894811 / 18645811200000000000000000000 : ℚ),
  (12853036326579044997018629 / 86323200000000000000000000 : ℚ),
  (6937824896631042112612589983 / 46614528000000000000000000000 : ℚ),
  (1523389806936870610932781 / 10242450000000000000000000 : ℚ),
  (171025489376934647237062993 / 1150976000000000000000000000 : ℚ),
  (155657061596541537525967879 / 1048826880000000000000000000 : ℚ),
  (24868126198319016078165523283 / 167812300800000000000000000000 : ℚ),
  (1596230232602919714062213 / 10790400000000000000000000 : ℚ),
  (275272625385618477628036627 / 1864581120000000000000000000 : ℚ),
  (7724401466206156548548891741 / 52441344000000000000000000000 : ℚ),
  (15219311874385893375719207 / 103587840000000000000000000 : ℚ),
  (2400996621880467868281373 / 16387920000000000000000000 : ℚ),
  (817030424484337049775089761 / 5593743360000000000000000000 : ℚ),
  (196353160116707755116239 / 1348800000000000000000000 : ℚ),
  (270466211970848376510982901 / 1864581120000000000000000000 : ℚ),
  (189440884568988552206226923 / 1311033600000000000000000000 : ℚ),
  (298135367463068869781703113 / 2071756800000000000000000000 : ℚ),
  (139141326534063918840139739 / 971136000000000000000000000 : ℚ),
  (23932470099323253537660021101 / 167812300800000000000000000000 : ℚ),
  (67295721075748857380939 / 474187500000000000000000 : ℚ),
  (1974417901028272880178684947 / 13984358400000000000000000000 : ℚ),
  (245467139131678451477687599 / 1748044800000000000000000000 : ℚ),
  (482122174990346739330416527 / 3452928000000000000000000000 : ℚ),
  (8087485765850481088847399 / 58268160000000000000000000 : ℚ),
  (4629475262099762627778291599 / 33562460160000000000000000000 : ℚ),
  (106469706301283164557374167 / 776908800000000000000000000 : ℚ),
  (1522817772107866696558497421 / 11187486720000000000000000000 : ℚ),
  (110751333348747466519757237 / 819396000000000000000000000 : ℚ),
  (416969307191027864272291261 / 3107635200000000000000000000 : ℚ),
  (4655362824224561897175242849 / 34960896000000000000000000000 : ℚ),
  (7390045413869796002911478327 / 55937433600000000000000000000 : ℚ),
  (471313287746848836668823 / 3596800000000000000000000 : ℚ),
  (2725522129134953954868660623 / 20976537600000000000000000000 : ℚ),
  (2701744356269393880361285759 / 20976537600000000000000000000 : ℚ),
  (330539996797649709135199853 / 2589696000000000000000000000 : ℚ),
  (224848357952564129773 / 1778203125000000000000 : ℚ),
  (4203020892590077324950754439 / 33562460160000000000000000000 : ℚ),
  (80271259282516466318089037 / 647424000000000000000000000 : ℚ),
  (20593035892158673168739263061 / 167812300800000000000000000000 : ℚ),
  (530607956041137181381465931 / 4370112000000000000000000000 : ℚ),
  (82935405922984701987343447 / 690585600000000000000000000 : ℚ),
  (830290601076843680398820311 / 6992179200000000000000000000 : ℚ),
  (984821089814619983779592401 / 8390615040000000000000000000 : ℚ),
  (1407820416903857920844123 / 12139200000000000000000000 : ℚ),
  (48057252057037205127629057807 / 419530752000000000000000000000 : ℚ),
  (1186253696858081369870395781 / 10488268800000000000000000000 : ℚ),
  (115637329588584295873649047 / 1035878400000000000000000000 : ℚ),
  (481315840450325058557476937 / 4370112000000000000000000000 : ℚ),
  (40506587234411645113887229 / 372916224000000000000000000 : ℚ),
  (46218152129980357567745267 / 431616000000000000000000000 : ℚ),
  (295125834967391481733323421 / 2796871680000000000000000000 : ℚ),
  (1064564427913025099678377 / 10242450000000000000000000 : ℚ),
  (3180092486612552768877923153 / 31076352000000000000000000000 : ℚ),
  (2112454845145045988372740681 / 20976537600000000000000000000 : ℚ),
  (20779128065532472361561798291 / 209765376000000000000000000000 : ℚ),
  (591129596629811470037551 / 6069600000000000000000000 : ℚ),
  (2007555621322820350004962267 / 20976537600000000000000000000 : ℚ),
  (4929388787347526081788909151 / 52441344000000000000000000000 : ℚ),
  (21240614902331359980550549 / 230195200000000000000000000 : ℚ),
  (29671087579491062826174937 / 327758400000000000000000000 : ℚ),
  (993044599476195747240251873 / 11187486720000000000000000000 : ℚ),
  (3378861935509095683991017 / 38845440000000000000000000 : ℚ),
  (744515577592985168237997437 / 8740224000000000000000000000 : ℚ),
  (218590215833121705511730099 / 2622067200000000000000000000 : ℚ),
  (46920321191007562251500347 / 575488000000000000000000000 : ℚ),
  (417854132587505449473879797 / 5244134400000000000000000000 : ℚ),
  (13057930863073920114541921393 / 167812300800000000000000000000 : ℚ),
  (32004069261293078088931 / 421500000000000000000000 : ℚ)]

/-! One kernel check per knot (bounded kernel caches). -/

theorem tar1686_k0 : checkTariffAt (1686 / 1000) tar1686 0 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k1 : checkTariffAt (1686 / 1000) tar1686 1 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k2 : checkTariffAt (1686 / 1000) tar1686 2 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k3 : checkTariffAt (1686 / 1000) tar1686 3 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k4 : checkTariffAt (1686 / 1000) tar1686 4 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k5 : checkTariffAt (1686 / 1000) tar1686 5 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k6 : checkTariffAt (1686 / 1000) tar1686 6 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k7 : checkTariffAt (1686 / 1000) tar1686 7 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k8 : checkTariffAt (1686 / 1000) tar1686 8 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k9 : checkTariffAt (1686 / 1000) tar1686 9 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k10 : checkTariffAt (1686 / 1000) tar1686 10 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k11 : checkTariffAt (1686 / 1000) tar1686 11 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k12 : checkTariffAt (1686 / 1000) tar1686 12 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k13 : checkTariffAt (1686 / 1000) tar1686 13 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k14 : checkTariffAt (1686 / 1000) tar1686 14 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k15 : checkTariffAt (1686 / 1000) tar1686 15 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k16 : checkTariffAt (1686 / 1000) tar1686 16 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k17 : checkTariffAt (1686 / 1000) tar1686 17 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k18 : checkTariffAt (1686 / 1000) tar1686 18 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k19 : checkTariffAt (1686 / 1000) tar1686 19 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k20 : checkTariffAt (1686 / 1000) tar1686 20 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k21 : checkTariffAt (1686 / 1000) tar1686 21 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k22 : checkTariffAt (1686 / 1000) tar1686 22 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k23 : checkTariffAt (1686 / 1000) tar1686 23 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k24 : checkTariffAt (1686 / 1000) tar1686 24 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k25 : checkTariffAt (1686 / 1000) tar1686 25 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k26 : checkTariffAt (1686 / 1000) tar1686 26 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k27 : checkTariffAt (1686 / 1000) tar1686 27 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k28 : checkTariffAt (1686 / 1000) tar1686 28 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k29 : checkTariffAt (1686 / 1000) tar1686 29 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k30 : checkTariffAt (1686 / 1000) tar1686 30 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k31 : checkTariffAt (1686 / 1000) tar1686 31 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k32 : checkTariffAt (1686 / 1000) tar1686 32 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k33 : checkTariffAt (1686 / 1000) tar1686 33 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k34 : checkTariffAt (1686 / 1000) tar1686 34 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k35 : checkTariffAt (1686 / 1000) tar1686 35 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k36 : checkTariffAt (1686 / 1000) tar1686 36 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k37 : checkTariffAt (1686 / 1000) tar1686 37 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k38 : checkTariffAt (1686 / 1000) tar1686 38 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k39 : checkTariffAt (1686 / 1000) tar1686 39 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k40 : checkTariffAt (1686 / 1000) tar1686 40 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k41 : checkTariffAt (1686 / 1000) tar1686 41 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k42 : checkTariffAt (1686 / 1000) tar1686 42 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k43 : checkTariffAt (1686 / 1000) tar1686 43 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k44 : checkTariffAt (1686 / 1000) tar1686 44 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k45 : checkTariffAt (1686 / 1000) tar1686 45 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k46 : checkTariffAt (1686 / 1000) tar1686 46 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k47 : checkTariffAt (1686 / 1000) tar1686 47 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k48 : checkTariffAt (1686 / 1000) tar1686 48 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k49 : checkTariffAt (1686 / 1000) tar1686 49 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k50 : checkTariffAt (1686 / 1000) tar1686 50 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k51 : checkTariffAt (1686 / 1000) tar1686 51 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k52 : checkTariffAt (1686 / 1000) tar1686 52 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k53 : checkTariffAt (1686 / 1000) tar1686 53 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k54 : checkTariffAt (1686 / 1000) tar1686 54 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k55 : checkTariffAt (1686 / 1000) tar1686 55 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k56 : checkTariffAt (1686 / 1000) tar1686 56 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k57 : checkTariffAt (1686 / 1000) tar1686 57 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k58 : checkTariffAt (1686 / 1000) tar1686 58 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k59 : checkTariffAt (1686 / 1000) tar1686 59 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k60 : checkTariffAt (1686 / 1000) tar1686 60 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k61 : checkTariffAt (1686 / 1000) tar1686 61 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k62 : checkTariffAt (1686 / 1000) tar1686 62 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k63 : checkTariffAt (1686 / 1000) tar1686 63 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k64 : checkTariffAt (1686 / 1000) tar1686 64 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k65 : checkTariffAt (1686 / 1000) tar1686 65 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k66 : checkTariffAt (1686 / 1000) tar1686 66 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k67 : checkTariffAt (1686 / 1000) tar1686 67 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k68 : checkTariffAt (1686 / 1000) tar1686 68 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k69 : checkTariffAt (1686 / 1000) tar1686 69 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k70 : checkTariffAt (1686 / 1000) tar1686 70 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k71 : checkTariffAt (1686 / 1000) tar1686 71 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k72 : checkTariffAt (1686 / 1000) tar1686 72 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k73 : checkTariffAt (1686 / 1000) tar1686 73 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k74 : checkTariffAt (1686 / 1000) tar1686 74 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k75 : checkTariffAt (1686 / 1000) tar1686 75 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k76 : checkTariffAt (1686 / 1000) tar1686 76 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k77 : checkTariffAt (1686 / 1000) tar1686 77 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k78 : checkTariffAt (1686 / 1000) tar1686 78 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k79 : checkTariffAt (1686 / 1000) tar1686 79 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k80 : checkTariffAt (1686 / 1000) tar1686 80 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k81 : checkTariffAt (1686 / 1000) tar1686 81 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k82 : checkTariffAt (1686 / 1000) tar1686 82 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k83 : checkTariffAt (1686 / 1000) tar1686 83 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k84 : checkTariffAt (1686 / 1000) tar1686 84 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k85 : checkTariffAt (1686 / 1000) tar1686 85 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k86 : checkTariffAt (1686 / 1000) tar1686 86 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k87 : checkTariffAt (1686 / 1000) tar1686 87 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k88 : checkTariffAt (1686 / 1000) tar1686 88 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k89 : checkTariffAt (1686 / 1000) tar1686 89 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k90 : checkTariffAt (1686 / 1000) tar1686 90 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k91 : checkTariffAt (1686 / 1000) tar1686 91 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k92 : checkTariffAt (1686 / 1000) tar1686 92 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k93 : checkTariffAt (1686 / 1000) tar1686 93 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k94 : checkTariffAt (1686 / 1000) tar1686 94 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k95 : checkTariffAt (1686 / 1000) tar1686 95 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k96 : checkTariffAt (1686 / 1000) tar1686 96 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k97 : checkTariffAt (1686 / 1000) tar1686 97 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k98 : checkTariffAt (1686 / 1000) tar1686 98 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k99 : checkTariffAt (1686 / 1000) tar1686 99 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k100 : checkTariffAt (1686 / 1000) tar1686 100 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k101 : checkTariffAt (1686 / 1000) tar1686 101 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k102 : checkTariffAt (1686 / 1000) tar1686 102 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k103 : checkTariffAt (1686 / 1000) tar1686 103 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k104 : checkTariffAt (1686 / 1000) tar1686 104 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k105 : checkTariffAt (1686 / 1000) tar1686 105 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k106 : checkTariffAt (1686 / 1000) tar1686 106 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k107 : checkTariffAt (1686 / 1000) tar1686 107 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k108 : checkTariffAt (1686 / 1000) tar1686 108 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k109 : checkTariffAt (1686 / 1000) tar1686 109 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k110 : checkTariffAt (1686 / 1000) tar1686 110 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k111 : checkTariffAt (1686 / 1000) tar1686 111 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k112 : checkTariffAt (1686 / 1000) tar1686 112 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k113 : checkTariffAt (1686 / 1000) tar1686 113 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k114 : checkTariffAt (1686 / 1000) tar1686 114 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k115 : checkTariffAt (1686 / 1000) tar1686 115 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k116 : checkTariffAt (1686 / 1000) tar1686 116 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k117 : checkTariffAt (1686 / 1000) tar1686 117 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k118 : checkTariffAt (1686 / 1000) tar1686 118 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k119 : checkTariffAt (1686 / 1000) tar1686 119 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k120 : checkTariffAt (1686 / 1000) tar1686 120 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k121 : checkTariffAt (1686 / 1000) tar1686 121 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k122 : checkTariffAt (1686 / 1000) tar1686 122 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k123 : checkTariffAt (1686 / 1000) tar1686 123 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k124 : checkTariffAt (1686 / 1000) tar1686 124 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k125 : checkTariffAt (1686 / 1000) tar1686 125 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k126 : checkTariffAt (1686 / 1000) tar1686 126 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k127 : checkTariffAt (1686 / 1000) tar1686 127 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k128 : checkTariffAt (1686 / 1000) tar1686 128 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k129 : checkTariffAt (1686 / 1000) tar1686 129 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k130 : checkTariffAt (1686 / 1000) tar1686 130 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k131 : checkTariffAt (1686 / 1000) tar1686 131 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k132 : checkTariffAt (1686 / 1000) tar1686 132 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k133 : checkTariffAt (1686 / 1000) tar1686 133 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k134 : checkTariffAt (1686 / 1000) tar1686 134 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k135 : checkTariffAt (1686 / 1000) tar1686 135 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k136 : checkTariffAt (1686 / 1000) tar1686 136 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k137 : checkTariffAt (1686 / 1000) tar1686 137 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k138 : checkTariffAt (1686 / 1000) tar1686 138 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k139 : checkTariffAt (1686 / 1000) tar1686 139 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k140 : checkTariffAt (1686 / 1000) tar1686 140 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k141 : checkTariffAt (1686 / 1000) tar1686 141 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k142 : checkTariffAt (1686 / 1000) tar1686 142 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k143 : checkTariffAt (1686 / 1000) tar1686 143 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1686_k144 : checkTariffAt (1686 / 1000) tar1686 144 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)

theorem tar1686_ok : checkTariffs (1686 / 1000) tar1686 = true :=
  checkTariffs_of_at (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append tar1686_k0
    tar1686_k1)
    tar1686_k2)
    tar1686_k3)
    tar1686_k4)
    tar1686_k5)
    tar1686_k6)
    tar1686_k7)
    tar1686_k8)
    tar1686_k9)
    tar1686_k10)
    tar1686_k11)
    tar1686_k12)
    tar1686_k13)
    tar1686_k14)
    tar1686_k15)
    tar1686_k16)
    tar1686_k17)
    tar1686_k18)
    tar1686_k19)
    tar1686_k20)
    tar1686_k21)
    tar1686_k22)
    tar1686_k23)
    tar1686_k24)
    tar1686_k25)
    tar1686_k26)
    tar1686_k27)
    tar1686_k28)
    tar1686_k29)
    tar1686_k30)
    tar1686_k31)
    tar1686_k32)
    tar1686_k33)
    tar1686_k34)
    tar1686_k35)
    tar1686_k36)
    tar1686_k37)
    tar1686_k38)
    tar1686_k39)
    tar1686_k40)
    tar1686_k41)
    tar1686_k42)
    tar1686_k43)
    tar1686_k44)
    tar1686_k45)
    tar1686_k46)
    tar1686_k47)
    tar1686_k48)
    tar1686_k49)
    tar1686_k50)
    tar1686_k51)
    tar1686_k52)
    tar1686_k53)
    tar1686_k54)
    tar1686_k55)
    tar1686_k56)
    tar1686_k57)
    tar1686_k58)
    tar1686_k59)
    tar1686_k60)
    tar1686_k61)
    tar1686_k62)
    tar1686_k63)
    tar1686_k64)
    tar1686_k65)
    tar1686_k66)
    tar1686_k67)
    tar1686_k68)
    tar1686_k69)
    tar1686_k70)
    tar1686_k71)
    tar1686_k72)
    tar1686_k73)
    tar1686_k74)
    tar1686_k75)
    tar1686_k76)
    tar1686_k77)
    tar1686_k78)
    tar1686_k79)
    tar1686_k80)
    tar1686_k81)
    tar1686_k82)
    tar1686_k83)
    tar1686_k84)
    tar1686_k85)
    tar1686_k86)
    tar1686_k87)
    tar1686_k88)
    tar1686_k89)
    tar1686_k90)
    tar1686_k91)
    tar1686_k92)
    tar1686_k93)
    tar1686_k94)
    tar1686_k95)
    tar1686_k96)
    tar1686_k97)
    tar1686_k98)
    tar1686_k99)
    tar1686_k100)
    tar1686_k101)
    tar1686_k102)
    tar1686_k103)
    tar1686_k104)
    tar1686_k105)
    tar1686_k106)
    tar1686_k107)
    tar1686_k108)
    tar1686_k109)
    tar1686_k110)
    tar1686_k111)
    tar1686_k112)
    tar1686_k113)
    tar1686_k114)
    tar1686_k115)
    tar1686_k116)
    tar1686_k117)
    tar1686_k118)
    tar1686_k119)
    tar1686_k120)
    tar1686_k121)
    tar1686_k122)
    tar1686_k123)
    tar1686_k124)
    tar1686_k125)
    tar1686_k126)
    tar1686_k127)
    tar1686_k128)
    tar1686_k129)
    tar1686_k130)
    tar1686_k131)
    tar1686_k132)
    tar1686_k133)
    tar1686_k134)
    tar1686_k135)
    tar1686_k136)
    tar1686_k137)
    tar1686_k138)
    tar1686_k139)
    tar1686_k140)
    tar1686_k141)
    tar1686_k142)
    tar1686_k143)
    tar1686_k144)

end Selector

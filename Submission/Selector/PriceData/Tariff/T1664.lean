-- Tariff table `tar1664`: the values `tariff (κ/144) (1664/1000)` for `κ ≤ 144`. Each knot is a
-- separate `decide +kernel` check through `checkTariffAt_of_fast`; `tar1664_ok` combines them.
import Submission.Selector.PriceFast

namespace Selector

/-- Tariffs at the knots `κ/144`, `κ ≤ 144`, for `γ = 1664/1000`. -/
def tar1664 : List ℚ := [
  (-71583 / 250000000000000000 : ℚ),
  (2143974537948857327571661 / 517570560000000000000000000 : ℚ),
  (1595962612889919056290123 / 194088960000000000000000000 : ℚ),
  (17599399263275468859293 / 1437696000000000000000000 : ℚ),
  (13099430591622306047941 / 808704000000000000000000 : ℚ),
  (25998677151035825377720567 / 1293926400000000000000000000 : ℚ),
  (179156667959660775724471 / 7488000000000000000000000 : ℚ),
  (26878449837489714896933569 / 970444800000000000000000000 : ℚ),
  (39685282651715122237747 / 1263600000000000000000000 : ℚ),
  (373314744058131756881159 / 10649600000000000000000000 : ℚ),
  (4687318108367112708733829 / 121305600000000000000000000 : ℚ),
  (181862620112531696439151313 / 4313088000000000000000000000 : ℚ),
  (41000022128361642376297 / 898560000000000000000000 : ℚ),
  (5856177191881658036026679 / 119439360000000000000000000 : ℚ),
  (254117181808495452994868689 / 4852224000000000000000000000 : ℚ),
  (666742236385003203092087 / 11980800000000000000000000 : ℚ),
  (69738292164426844905439 / 1184625000000000000000000 : ℚ),
  (80258696366236437578870789 / 1293926400000000000000000000 : ℚ),
  (86693403638330421532513 / 1331200000000000000000000 : ℚ),
  (661461534907889983375412027 / 9704448000000000000000000000 : ℚ),
  (4314634628414297032675909 / 60652800000000000000000000 : ℚ),
  (35488219945140745329902761 / 479232000000000000000000000 : ℚ),
  (74634787248679204090407931 / 970444800000000000000000000 : ℚ),
  (6875355255540019623427963 / 86261760000000000000000000 : ℚ),
  (28936160904084138124447 / 351000000000000000000000 : ℚ),
  (44053238190472206492159599 / 517570560000000000000000000 : ℚ),
  (3638431908986624579155319 / 41472000000000000000000000 : ℚ),
  (480775571993997359410043 / 5324800000000000000000000 : ℚ),
  (750384562886224663805191 / 8087040000000000000000000 : ℚ),
  (3696556560692163027843299867 / 38817792000000000000000000000 : ℚ),
  (77962849995188447656111 / 798720000000000000000000 : ℚ),
  (1293056208091746831466857289 / 12939264000000000000000000000 : ℚ),
  (24213183821251149091949 / 236925000000000000000000 : ℚ),
  (1667803348018667083943963 / 15974400000000000000000000 : ℚ),
  (64628133690360164300176207 / 606528000000000000000000000 : ℚ),
  (281160878736713820288979679 / 2587852800000000000000000000 : ℚ),
  (18417395978699990803701 / 166400000000000000000000 : ℚ),
  (7288669625702092501868911 / 64696320000000000000000000 : ℚ),
  (22238993494314250720872953 / 194088960000000000000000000 : ℚ),
  (12878096084609616516354503 / 110592000000000000000000000 : ℚ),
  (184479966445338109489 / 1560000000000000000000 : ℚ),
  (4658530489132857440140149137 / 38817792000000000000000000000 : ℚ),
  (729083174166942018293353 / 5990400000000000000000000 : ℚ),
  (957649805579861524597284763 / 7763558400000000000000000000 : ℚ),
  (37889941879158178520028017 / 303264000000000000000000000 : ℚ),
  (673451530904920557779289 / 5324800000000000000000000 : ℚ),
  (5173863142170621275620261 / 40435200000000000000000000 : ℚ),
  (251113295452639858526631647 / 1940889600000000000000000000 : ℚ),
  (61192445550921635593 / 468000000000000000000 : ℚ),
  (2563381173673907837632863719 / 19408896000000000000000000000 : ℚ),
  (25879636812401819457631577 / 194088960000000000000000000 : ℚ),
  (193446460851484668006569033 / 1437696000000000000000000000 : ℚ),
  (253276776387613823739703 / 1866240000000000000000000 : ℚ),
  (22130201672167251010610263 / 161740800000000000000000000 : ℚ),
  (458877098582313619002981 / 3328000000000000000000000 : ℚ),
  (539145300733661757317002139 / 3881779200000000000000000000 : ℚ),
  (10602722587873771857163919 / 75816000000000000000000000 : ℚ),
  (5059055062533615195397921 / 35942400000000000000000000 : ℚ),
  (137425594205821360336909229 / 970444800000000000000000000 : ℚ),
  (345521328247124854729170839 / 2426112000000000000000000000 : ℚ),
  (643257688696574193863887 / 4492800000000000000000000 : ℚ),
  (174539185527349247106600289 / 1213056000000000000000000000 : ℚ),
  (7696678356751590393231 / 53248000000000000000000 : ℚ),
  (61834129477701934382697 / 425984000000000000000000 : ℚ),
  (345247710372286535165123 / 2369250000000000000000000 : ℚ),
  (727769731937550081625921 / 4976640000000000000000000 : ℚ),
  (26365030030070365921250929 / 179712000000000000000000000 : ℚ),
  (7050964793661969962883767 / 47923200000000000000000000 : ℚ),
  (1118344580237188773810007 / 7581600000000000000000000 : ℚ),
  (212547786184372497391186873 / 1437696000000000000000000000 : ℚ),
  (143747373186651820967300651 / 970444800000000000000000000 : ℚ),
  (79989638102638275110981863 / 539136000000000000000000000 : ℚ),
  (3090107883443285163417 / 20800000000000000000000 : ℚ),
  (19242658781007580513945099 / 129392640000000000000000000 : ℚ),
  (15044306840520343259518909 / 101088000000000000000000000 : ℚ),
  (1427048731105352553390923 / 9584640000000000000000000 : ℚ),
  (62721507568533237019267 / 421200000000000000000000 : ℚ),
  (1155926021227543835085113119 / 7763558400000000000000000000 : ℚ),
  (411482283599632378137611 / 2764800000000000000000000 : ℚ),
  (1924391213433409953594491599 / 12939264000000000000000000000 : ℚ),
  (10430290283156139348997 / 70200000000000000000000 : ℚ),
  (7901654858953577678878251 / 53248000000000000000000000 : ℚ),
  (143787725195049447441445501 / 970444800000000000000000000 : ℚ),
  (287057866172988277603830043 / 1940889600000000000000000000 : ℚ),
  (184197129720908502827471 / 1248000000000000000000000 : ℚ),
  (25403803591446920394080681 / 172523520000000000000000000 : ℚ),
  (712617299535656062295906047 / 4852224000000000000000000000 : ℚ),
  (350897007165846392688529 / 2396160000000000000000000 : ℚ),
  (55338392619463008998077 / 379080000000000000000000 : ℚ),
  (75297524031448613235686401 / 517570560000000000000000000 : ℚ),
  (19295392502473616753837 / 133120000000000000000000 : ℚ),
  (215551311542331062532487547 / 1492992000000000000000000000 : ℚ),
  (8719880435507413444158811 / 60652800000000000000000000 : ℚ),
  (13717829183448318183554851 / 95846400000000000000000000 : ℚ),
  (34558389631815257674946387 / 242611200000000000000000000 : ℚ),
  (122257872224794121877838937 / 862617600000000000000000000 : ℚ),
  (2474194668872928850129 / 17550000000000000000000 : ℚ),
  (1088422794255425576143253449 / 7763558400000000000000000000 : ℚ),
  (45086617540304739041204303 / 323481600000000000000000000 : ℚ),
  (1844094397588694137561609 / 13312000000000000000000000 : ℚ),
  (3339428466847126363123897 / 24261120000000000000000000 : ℚ),
  (44229408558956226166744073 / 323481600000000000000000000 : ℚ),
  (976060323027219953324953 / 7188480000000000000000000 : ℚ),
  (1046538341253532187557136033 / 7763558400000000000000000000 : ℚ),
  (390132428268648370494679 / 2916000000000000000000000 : ℚ),
  (38170334932029152892312737 / 287539200000000000000000000 : ℚ),
  (638920574253693291440881021 / 4852224000000000000000000000 : ℚ),
  (20274267496439889623681503 / 155271168000000000000000000 : ℚ),
  (5384749943540626557799 / 41600000000000000000000 : ℚ),
  (995906667996911802076882111 / 7763558400000000000000000000 : ℚ),
  (24666645058986004898193749 / 194088960000000000000000000 : ℚ),
  (22620465528315154519003519 / 179712000000000000000000000 : ℚ),
  (11810604463802995782023 / 94770000000000000000000 : ℚ),
  (7980256140868035159175067 / 64696320000000000000000000 : ℚ),
  (21933455368251632182620137 / 179712000000000000000000000 : ℚ),
  (62480761013760306991469791 / 517570560000000000000000000 : ℚ),
  (72397831887460445308892839 / 606528000000000000000000000 : ℚ),
  (48325991385074430883473 / 409600000000000000000000 : ℚ),
  (113131281391574114528040941 / 970444800000000000000000000 : ℚ),
  (297977841923402983549743581 / 2587852800000000000000000000 : ℚ),
  (5320600036294739423141 / 46800000000000000000000 : ℚ),
  (1088904740121731383460260241 / 9704448000000000000000000000 : ℚ),
  (107429601851782841972699791 / 970444800000000000000000000 : ℚ),
  (10463774856491660166219541 / 95846400000000000000000000 : ℚ),
  (21758167218098906709729757 / 202176000000000000000000000 : ℚ),
  (3293133433575270791537081 / 31054233600000000000000000 : ℚ),
  (173799282368142575805943 / 1664000000000000000000000 : ℚ),
  (798300284647380295079506271 / 7763558400000000000000000000 : ℚ),
  (443947881813580111741 / 4387500000000000000000 : ℚ),
  (17885185934394094466251409 / 179712000000000000000000000 : ℚ),
  (7303492732368098229509017 / 74649600000000000000000000 : ℚ),
  (414625482701631588283683181 / 4313088000000000000000000000 : ℚ),
  (212074878228520618322899 / 2246400000000000000000000 : ℚ),
  (143876166632354411145096383 / 1552711680000000000000000000 : ℚ),
  (44104929639466758422108969 / 485222400000000000000000000 : ℚ),
  (59313077058954840838849 / 665600000000000000000000 : ℚ),
  (1103239284337362538986889 / 12636000000000000000000000 : ℚ),
  (132737825766947704507829401 / 1552711680000000000000000000 : ℚ),
  (300651505189046414476499 / 3594240000000000000000000 : ℚ),
  (529156125546749379837008587 / 6469632000000000000000000000 : ℚ),
  (151472699881871900623753 / 1895400000000000000000000 : ℚ),
  (56087451024292697242540067 / 718848000000000000000000000 : ℚ),
  (24621956138981842824291743 / 323481600000000000000000000 : ℚ),
  (44306331613363499001700829 / 597196800000000000000000000 : ℚ),
  (939243560976338296243 / 13000000000000000000000 : ℚ)]

/-! One kernel check per knot (bounded kernel caches). -/

theorem tar1664_k0 : checkTariffAt (1664 / 1000) tar1664 0 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k1 : checkTariffAt (1664 / 1000) tar1664 1 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k2 : checkTariffAt (1664 / 1000) tar1664 2 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k3 : checkTariffAt (1664 / 1000) tar1664 3 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k4 : checkTariffAt (1664 / 1000) tar1664 4 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k5 : checkTariffAt (1664 / 1000) tar1664 5 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k6 : checkTariffAt (1664 / 1000) tar1664 6 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k7 : checkTariffAt (1664 / 1000) tar1664 7 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k8 : checkTariffAt (1664 / 1000) tar1664 8 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k9 : checkTariffAt (1664 / 1000) tar1664 9 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k10 : checkTariffAt (1664 / 1000) tar1664 10 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k11 : checkTariffAt (1664 / 1000) tar1664 11 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k12 : checkTariffAt (1664 / 1000) tar1664 12 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k13 : checkTariffAt (1664 / 1000) tar1664 13 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k14 : checkTariffAt (1664 / 1000) tar1664 14 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k15 : checkTariffAt (1664 / 1000) tar1664 15 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k16 : checkTariffAt (1664 / 1000) tar1664 16 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k17 : checkTariffAt (1664 / 1000) tar1664 17 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k18 : checkTariffAt (1664 / 1000) tar1664 18 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k19 : checkTariffAt (1664 / 1000) tar1664 19 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k20 : checkTariffAt (1664 / 1000) tar1664 20 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k21 : checkTariffAt (1664 / 1000) tar1664 21 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k22 : checkTariffAt (1664 / 1000) tar1664 22 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k23 : checkTariffAt (1664 / 1000) tar1664 23 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k24 : checkTariffAt (1664 / 1000) tar1664 24 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k25 : checkTariffAt (1664 / 1000) tar1664 25 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k26 : checkTariffAt (1664 / 1000) tar1664 26 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k27 : checkTariffAt (1664 / 1000) tar1664 27 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k28 : checkTariffAt (1664 / 1000) tar1664 28 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k29 : checkTariffAt (1664 / 1000) tar1664 29 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k30 : checkTariffAt (1664 / 1000) tar1664 30 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k31 : checkTariffAt (1664 / 1000) tar1664 31 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k32 : checkTariffAt (1664 / 1000) tar1664 32 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k33 : checkTariffAt (1664 / 1000) tar1664 33 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k34 : checkTariffAt (1664 / 1000) tar1664 34 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k35 : checkTariffAt (1664 / 1000) tar1664 35 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k36 : checkTariffAt (1664 / 1000) tar1664 36 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k37 : checkTariffAt (1664 / 1000) tar1664 37 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k38 : checkTariffAt (1664 / 1000) tar1664 38 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k39 : checkTariffAt (1664 / 1000) tar1664 39 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k40 : checkTariffAt (1664 / 1000) tar1664 40 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k41 : checkTariffAt (1664 / 1000) tar1664 41 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k42 : checkTariffAt (1664 / 1000) tar1664 42 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k43 : checkTariffAt (1664 / 1000) tar1664 43 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k44 : checkTariffAt (1664 / 1000) tar1664 44 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k45 : checkTariffAt (1664 / 1000) tar1664 45 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k46 : checkTariffAt (1664 / 1000) tar1664 46 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k47 : checkTariffAt (1664 / 1000) tar1664 47 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k48 : checkTariffAt (1664 / 1000) tar1664 48 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k49 : checkTariffAt (1664 / 1000) tar1664 49 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k50 : checkTariffAt (1664 / 1000) tar1664 50 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k51 : checkTariffAt (1664 / 1000) tar1664 51 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k52 : checkTariffAt (1664 / 1000) tar1664 52 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k53 : checkTariffAt (1664 / 1000) tar1664 53 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k54 : checkTariffAt (1664 / 1000) tar1664 54 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k55 : checkTariffAt (1664 / 1000) tar1664 55 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k56 : checkTariffAt (1664 / 1000) tar1664 56 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k57 : checkTariffAt (1664 / 1000) tar1664 57 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k58 : checkTariffAt (1664 / 1000) tar1664 58 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k59 : checkTariffAt (1664 / 1000) tar1664 59 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k60 : checkTariffAt (1664 / 1000) tar1664 60 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k61 : checkTariffAt (1664 / 1000) tar1664 61 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k62 : checkTariffAt (1664 / 1000) tar1664 62 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k63 : checkTariffAt (1664 / 1000) tar1664 63 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k64 : checkTariffAt (1664 / 1000) tar1664 64 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k65 : checkTariffAt (1664 / 1000) tar1664 65 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k66 : checkTariffAt (1664 / 1000) tar1664 66 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k67 : checkTariffAt (1664 / 1000) tar1664 67 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k68 : checkTariffAt (1664 / 1000) tar1664 68 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k69 : checkTariffAt (1664 / 1000) tar1664 69 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k70 : checkTariffAt (1664 / 1000) tar1664 70 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k71 : checkTariffAt (1664 / 1000) tar1664 71 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k72 : checkTariffAt (1664 / 1000) tar1664 72 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k73 : checkTariffAt (1664 / 1000) tar1664 73 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k74 : checkTariffAt (1664 / 1000) tar1664 74 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k75 : checkTariffAt (1664 / 1000) tar1664 75 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k76 : checkTariffAt (1664 / 1000) tar1664 76 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k77 : checkTariffAt (1664 / 1000) tar1664 77 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k78 : checkTariffAt (1664 / 1000) tar1664 78 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k79 : checkTariffAt (1664 / 1000) tar1664 79 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k80 : checkTariffAt (1664 / 1000) tar1664 80 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k81 : checkTariffAt (1664 / 1000) tar1664 81 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k82 : checkTariffAt (1664 / 1000) tar1664 82 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k83 : checkTariffAt (1664 / 1000) tar1664 83 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k84 : checkTariffAt (1664 / 1000) tar1664 84 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k85 : checkTariffAt (1664 / 1000) tar1664 85 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k86 : checkTariffAt (1664 / 1000) tar1664 86 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k87 : checkTariffAt (1664 / 1000) tar1664 87 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k88 : checkTariffAt (1664 / 1000) tar1664 88 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k89 : checkTariffAt (1664 / 1000) tar1664 89 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k90 : checkTariffAt (1664 / 1000) tar1664 90 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k91 : checkTariffAt (1664 / 1000) tar1664 91 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k92 : checkTariffAt (1664 / 1000) tar1664 92 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k93 : checkTariffAt (1664 / 1000) tar1664 93 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k94 : checkTariffAt (1664 / 1000) tar1664 94 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k95 : checkTariffAt (1664 / 1000) tar1664 95 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k96 : checkTariffAt (1664 / 1000) tar1664 96 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k97 : checkTariffAt (1664 / 1000) tar1664 97 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k98 : checkTariffAt (1664 / 1000) tar1664 98 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k99 : checkTariffAt (1664 / 1000) tar1664 99 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k100 : checkTariffAt (1664 / 1000) tar1664 100 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k101 : checkTariffAt (1664 / 1000) tar1664 101 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k102 : checkTariffAt (1664 / 1000) tar1664 102 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k103 : checkTariffAt (1664 / 1000) tar1664 103 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k104 : checkTariffAt (1664 / 1000) tar1664 104 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k105 : checkTariffAt (1664 / 1000) tar1664 105 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k106 : checkTariffAt (1664 / 1000) tar1664 106 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k107 : checkTariffAt (1664 / 1000) tar1664 107 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k108 : checkTariffAt (1664 / 1000) tar1664 108 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k109 : checkTariffAt (1664 / 1000) tar1664 109 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k110 : checkTariffAt (1664 / 1000) tar1664 110 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k111 : checkTariffAt (1664 / 1000) tar1664 111 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k112 : checkTariffAt (1664 / 1000) tar1664 112 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k113 : checkTariffAt (1664 / 1000) tar1664 113 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k114 : checkTariffAt (1664 / 1000) tar1664 114 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k115 : checkTariffAt (1664 / 1000) tar1664 115 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k116 : checkTariffAt (1664 / 1000) tar1664 116 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k117 : checkTariffAt (1664 / 1000) tar1664 117 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k118 : checkTariffAt (1664 / 1000) tar1664 118 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k119 : checkTariffAt (1664 / 1000) tar1664 119 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k120 : checkTariffAt (1664 / 1000) tar1664 120 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k121 : checkTariffAt (1664 / 1000) tar1664 121 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k122 : checkTariffAt (1664 / 1000) tar1664 122 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k123 : checkTariffAt (1664 / 1000) tar1664 123 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k124 : checkTariffAt (1664 / 1000) tar1664 124 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k125 : checkTariffAt (1664 / 1000) tar1664 125 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k126 : checkTariffAt (1664 / 1000) tar1664 126 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k127 : checkTariffAt (1664 / 1000) tar1664 127 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k128 : checkTariffAt (1664 / 1000) tar1664 128 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k129 : checkTariffAt (1664 / 1000) tar1664 129 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k130 : checkTariffAt (1664 / 1000) tar1664 130 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k131 : checkTariffAt (1664 / 1000) tar1664 131 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k132 : checkTariffAt (1664 / 1000) tar1664 132 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k133 : checkTariffAt (1664 / 1000) tar1664 133 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k134 : checkTariffAt (1664 / 1000) tar1664 134 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k135 : checkTariffAt (1664 / 1000) tar1664 135 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k136 : checkTariffAt (1664 / 1000) tar1664 136 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k137 : checkTariffAt (1664 / 1000) tar1664 137 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k138 : checkTariffAt (1664 / 1000) tar1664 138 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k139 : checkTariffAt (1664 / 1000) tar1664 139 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k140 : checkTariffAt (1664 / 1000) tar1664 140 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k141 : checkTariffAt (1664 / 1000) tar1664 141 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k142 : checkTariffAt (1664 / 1000) tar1664 142 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k143 : checkTariffAt (1664 / 1000) tar1664 143 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1664_k144 : checkTariffAt (1664 / 1000) tar1664 144 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)

theorem tar1664_ok : checkTariffs (1664 / 1000) tar1664 = true :=
  checkTariffs_of_at (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append tar1664_k0
    tar1664_k1)
    tar1664_k2)
    tar1664_k3)
    tar1664_k4)
    tar1664_k5)
    tar1664_k6)
    tar1664_k7)
    tar1664_k8)
    tar1664_k9)
    tar1664_k10)
    tar1664_k11)
    tar1664_k12)
    tar1664_k13)
    tar1664_k14)
    tar1664_k15)
    tar1664_k16)
    tar1664_k17)
    tar1664_k18)
    tar1664_k19)
    tar1664_k20)
    tar1664_k21)
    tar1664_k22)
    tar1664_k23)
    tar1664_k24)
    tar1664_k25)
    tar1664_k26)
    tar1664_k27)
    tar1664_k28)
    tar1664_k29)
    tar1664_k30)
    tar1664_k31)
    tar1664_k32)
    tar1664_k33)
    tar1664_k34)
    tar1664_k35)
    tar1664_k36)
    tar1664_k37)
    tar1664_k38)
    tar1664_k39)
    tar1664_k40)
    tar1664_k41)
    tar1664_k42)
    tar1664_k43)
    tar1664_k44)
    tar1664_k45)
    tar1664_k46)
    tar1664_k47)
    tar1664_k48)
    tar1664_k49)
    tar1664_k50)
    tar1664_k51)
    tar1664_k52)
    tar1664_k53)
    tar1664_k54)
    tar1664_k55)
    tar1664_k56)
    tar1664_k57)
    tar1664_k58)
    tar1664_k59)
    tar1664_k60)
    tar1664_k61)
    tar1664_k62)
    tar1664_k63)
    tar1664_k64)
    tar1664_k65)
    tar1664_k66)
    tar1664_k67)
    tar1664_k68)
    tar1664_k69)
    tar1664_k70)
    tar1664_k71)
    tar1664_k72)
    tar1664_k73)
    tar1664_k74)
    tar1664_k75)
    tar1664_k76)
    tar1664_k77)
    tar1664_k78)
    tar1664_k79)
    tar1664_k80)
    tar1664_k81)
    tar1664_k82)
    tar1664_k83)
    tar1664_k84)
    tar1664_k85)
    tar1664_k86)
    tar1664_k87)
    tar1664_k88)
    tar1664_k89)
    tar1664_k90)
    tar1664_k91)
    tar1664_k92)
    tar1664_k93)
    tar1664_k94)
    tar1664_k95)
    tar1664_k96)
    tar1664_k97)
    tar1664_k98)
    tar1664_k99)
    tar1664_k100)
    tar1664_k101)
    tar1664_k102)
    tar1664_k103)
    tar1664_k104)
    tar1664_k105)
    tar1664_k106)
    tar1664_k107)
    tar1664_k108)
    tar1664_k109)
    tar1664_k110)
    tar1664_k111)
    tar1664_k112)
    tar1664_k113)
    tar1664_k114)
    tar1664_k115)
    tar1664_k116)
    tar1664_k117)
    tar1664_k118)
    tar1664_k119)
    tar1664_k120)
    tar1664_k121)
    tar1664_k122)
    tar1664_k123)
    tar1664_k124)
    tar1664_k125)
    tar1664_k126)
    tar1664_k127)
    tar1664_k128)
    tar1664_k129)
    tar1664_k130)
    tar1664_k131)
    tar1664_k132)
    tar1664_k133)
    tar1664_k134)
    tar1664_k135)
    tar1664_k136)
    tar1664_k137)
    tar1664_k138)
    tar1664_k139)
    tar1664_k140)
    tar1664_k141)
    tar1664_k142)
    tar1664_k143)
    tar1664_k144)

end Selector

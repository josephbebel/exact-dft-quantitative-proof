-- Tariff table `tar1653`: the values `tariff (κ/144) (1653/1000)` for `κ ≤ 144`. Each knot is a
-- separate `decide +kernel` check through `checkTariffAt_of_fast`; `tar1653_ok` combines them.
import Submission.Selector.PriceFast

namespace Selector

/-- Tariffs at the knots `κ/144`, `κ ≤ 144`, for `γ = 1653/1000`. -/
def tar1653 : List ℚ := [
  (-71583 / 250000000000000000 : ℚ),
  (6860377273124896402557450281 / 1645277184000000000000000000000 : ℚ),
  (170218951331388259062388229 / 20565964800000000000000000000 : ℚ),
  (50052932190128234971643473 / 4062412800000000000000000000 : ℚ),
  (83819301920996506002851987 / 5141491200000000000000000000 : ℚ),
  (2217985492424952556314639361 / 109685145600000000000000000000 : ℚ),
  (61133206590539202769155521 / 2539008000000000000000000000 : ℚ),
  (9171172005608389041594672157 / 329055436800000000000000000000 : ℚ),
  (1692529287860369463872177 / 53557200000000000000000000 : ℚ),
  (9552319618254162947496151 / 270827520000000000000000000 : ℚ),
  (319817522176829506648058149 / 8226385920000000000000000000 : ℚ),
  (17448530068270908974265175987 / 411319296000000000000000000000 : ℚ),
  (194244689218729360543303 / 4231680000000000000000000 : ℚ),
  (3245932348518547418899898141 / 65811087360000000000000000000 : ℚ),
  (17334442808063150365582229 / 329055436800000000000000000 : ℚ),
  (170544884705349662291960993 / 3046809600000000000000000000 : ℚ),
  (7927618796749807959947023 / 133893000000000000000000000 : ℚ),
  (5131672668683320972139021711 / 82263859200000000000000000000 : ℚ),
  (11085502566064687104234779 / 169267200000000000000000000 : ℚ),
  (989190473234023032482267537 / 14432256000000000000000000000 : ℚ),
  (367761227538514329410731331 / 5141491200000000000000000000 : ℚ),
  (4536999510555977427393202081 / 60936192000000000000000000000 : ℚ),
  (3180354345628238457204803179 / 41131929600000000000000000000 : ℚ),
  (2197157407835577955988671273 / 27421286400000000000000000000 : ℚ),
  (9862926916893299925279929 / 119016000000000000000000000 : ℚ),
  (1126091686347517869994839761 / 13162217472000000000000000000 : ℚ),
  (4533714037244329566822118333 / 51414912000000000000000000000 : ℚ),
  (40959562781505235921996563 / 451379200000000000000000000 : ℚ),
  (3995262591931464029752723 / 42845760000000000000000000 : ℚ),
  (150805214324901671405050447 / 1575936000000000000000000000 : ℚ),
  (16601405507172686620144549 / 169267200000000000000000000 : ℚ),
  (16519352272992545054046655213 / 164527718400000000000000000000 : ℚ),
  (229118685465199803595279 / 2231550000000000000000000 : ℚ),
  (213036265030029557972132903 / 2031206400000000000000000000 : ℚ),
  (733742468336190598795482319 / 6855321600000000000000000000 : ℚ),
  (797962254015789506596013317 / 7312343040000000000000000000 : ℚ),
  (11759886763707310235516257 / 105792000000000000000000000 : ℚ),
  (310238996791585085100215783 / 2742128640000000000000000000 : ℚ),
  (6227068582124057262770321 / 54120960000000000000000000 : ℚ),
  (8246257272880896554903939 / 70528000000000000000000000 : ℚ),
  (12717532050932930642017793 / 107114400000000000000000000 : ℚ),
  (1835381316967830615892185317 / 15234048000000000000000000000 : ℚ),
  (186119313097926569678200859 / 1523404800000000000000000000 : ℚ),
  (8148193112389068950259606041 / 65811087360000000000000000000 : ℚ),
  (1074529207596234406657330241 / 8569152000000000000000000000 : ℚ),
  (42967844358700113749438107 / 338534400000000000000000000 : ℚ),
  (4400993931714326517974240179 / 34276608000000000000000000000 : ℚ),
  (21358210524835497911198639057 / 164527718400000000000000000000 : ℚ),
  (97578243975794592107437 / 743850000000000000000000 : ℚ),
  (54496085061156189827030644333 / 411319296000000000000000000000 : ℚ),
  (183377751591186407867837867 / 1371064320000000000000000000 : ℚ),
  (411175779479197064406216283 / 3046809600000000000000000000 : ℚ),
  (58315046146332243937586423 / 428457600000000000000000000 : ℚ),
  (45147691526215240088894443903 / 329055436800000000000000000000 : ℚ),
  (19501162191810969795143079 / 141056000000000000000000000 : ℚ),
  (45819934366591583947427992799 / 329055436800000000000000000000 : ℚ),
  (45049494553847316843106097 / 321343200000000000000000000 : ℚ),
  (7541370667066883368550263 / 53452800000000000000000000 : ℚ),
  (100650957423570708514339751 / 709171200000000000000000000 : ℚ),
  (23481453237308953374546824651 / 164527718400000000000000000000 : ℚ),
  (27319091666845803268880009 / 190425600000000000000000000 : ℚ),
  (7905937158155278375077521359 / 54842572800000000000000000000 : ℚ),
  (59559665061495415575269069 / 411319296000000000000000000 : ℚ),
  (7875530302692093106775051 / 54165504000000000000000000 : ℚ),
  (4885263709811451065095739 / 33473250000000000000000000 : ℚ),
  (12047153020492795948177717451 / 82263859200000000000000000000 : ℚ),
  (1118924195161063809057941777 / 7617024000000000000000000000 : ℚ),
  (2423548406414338611499079107 / 16452771840000000000000000000 : ℚ),
  (75920427867495097973284501 / 514149120000000000000000000 : ℚ),
  (300567753862476981955601477 / 2031206400000000000000000000 : ℚ),
  (6097476180860698369283130479 / 41131929600000000000000000000 : ℚ),
  (244263544397522484144186699551 / 1645277184000000000000000000000 : ℚ),
  (19656157608127805489749 / 132240000000000000000000 : ℚ),
  (3059640583702153216116578837 / 20565964800000000000000000000 : ℚ),
  (3826809636733572309470251679 / 25707456000000000000000000000 : ℚ),
  (10081829087515254793965143 / 67706880000000000000000000 : ℚ),
  (201471895815983640821172551 / 1353024000000000000000000000 : ℚ),
  (382688504125814454988912897 / 2570745600000000000000000000 : ℚ),
  (113324810698783369512155459 / 761702400000000000000000000 : ℚ),
  (24457336470697881070107901807 / 164527718400000000000000000000 : ℚ),
  (5964273899889922578822017 / 40167900000000000000000000 : ℚ),
  (334639465929068786864416027 / 2256896000000000000000000000 : ℚ),
  (253688122826791856218058281 / 1713830400000000000000000000 : ℚ),
  (12153131987623184179576668401 / 82263859200000000000000000000 : ℚ),
  (2599011875188391043678739 / 17632000000000000000000000 : ℚ),
  (24191036757277304623234353269 / 164527718400000000000000000000 : ℚ),
  (15077340959538662020460288617 / 102829824000000000000000000000 : ℚ),
  (6143064138270450165416489 / 42024960000000000000000000 : ℚ),
  (2340835804550325150344581 / 16067160000000000000000000 : ℚ),
  (79613344471231699310478836107 / 548425728000000000000000000000 : ℚ),
  (24477058025924761931224579 / 169267200000000000000000000 : ℚ),
  (236933199932264421663463484887 / 1645277184000000000000000000000 : ℚ),
  (6142951110117428816685661 / 42845760000000000000000000 : ℚ),
  (173915609725185888082187309 / 1218723840000000000000000000 : ℚ),
  (29203018988670320107911031457 / 205659648000000000000000000000 : ℚ),
  (2446360618629143780780634401 / 17318707200000000000000000000 : ℚ),
  (87079495169969080870633 / 619875000000000000000000 : ℚ),
  (3829889197399577248847768593 / 27421286400000000000000000000 : ℚ),
  (59480138860894925000187913 / 428457600000000000000000000 : ℚ),
  (233496844446640383985549847 / 1692672000000000000000000000 : ℚ),
  (1043794654052117434280153 / 7617024000000000000000000 : ℚ),
  (223906564007014617846567707423 / 1645277184000000000000000000000 : ℚ),
  (102916843017972127767026843 / 761702400000000000000000000 : ℚ),
  (44128357279279967619906543671 / 329055436800000000000000000000 : ℚ),
  (427600525772726276971477069 / 3213432000000000000000000000 : ℚ),
  (321733505709119376926464201 / 2437447680000000000000000000 : ℚ),
  (26919801637713165308577409913 / 205659648000000000000000000000 : ℚ),
  (42699408556245365113007015707 / 329055436800000000000000000000 : ℚ),
  (566879626316035527537 / 4408000000000000000000 : ℚ),
  (69876008123328535765895048191 / 548425728000000000000000000000 : ℚ),
  (1297635830004854795989822063 / 10282982400000000000000000000 : ℚ),
  (2537882556276641519352981803 / 20312064000000000000000000000 : ℚ),
  (1987001561336672119835149 / 16067160000000000000000000 : ℚ),
  (2684317622310177088249584109 / 21937029120000000000000000000 : ℚ),
  (48521866579931811213024329 / 400896000000000000000000000 : ℚ),
  (875108363300732137189771001 / 7312343040000000000000000000 : ℚ),
  (104860672737227930505202559 / 886464000000000000000000000 : ℚ),
  (158272001211826355351594243 / 1354137600000000000000000000 : ℚ),
  (4748431454591845075859368313 / 41131929600000000000000000000 : ℚ),
  (187532393875161011884104414247 / 1645277184000000000000000000000 : ℚ),
  (2677756668881493474207919 / 23803200000000000000000000 : ℚ),
  (60866783013333751609798902329 / 548425728000000000000000000000 : ℚ),
  (4501861623196616643538835947 / 41131929600000000000000000000 : ℚ),
  (657442713081493711876620887 / 6093619200000000000000000000 : ℚ),
  (1366454631622573170598132783 / 12853728000000000000000000000 : ℚ),
  (1378120671260358148211030059 / 13162217472000000000000000000 : ℚ),
  (87236029187490611370572149 / 846336000000000000000000000 : ℚ),
  (173825099304740003869175309 / 1713830400000000000000000000 : ℚ),
  (111301999638790593415997 / 1115775000000000000000000 : ℚ),
  (5975392973695267432790183911 / 60936192000000000000000000000 : ℚ),
  (3962877976703101275556807363 / 41131929600000000000000000000 : ℚ),
  (77830311179657031001717864441 / 822638592000000000000000000000 : ℚ),
  (17682029672820166153236697 / 190425600000000000000000000 : ℚ),
  (788695126621193972620267457 / 8659353600000000000000000000 : ℚ),
  (6120801877749871638860300503 / 68553216000000000000000000000 : ℚ),
  (19741406820346097644806061 / 225689600000000000000000000 : ℚ),
  (137597176738010979692817481 / 1606716000000000000000000000 : ℚ),
  (5514152176249611215085937657 / 65811087360000000000000000000 : ℚ),
  (554643366791645691501767 / 6770688000000000000000000 : ℚ),
  (2926082284832709274084813099 / 36561715200000000000000000000 : ℚ),
  (25105563990691864293807413 / 321343200000000000000000000 : ℚ),
  (515964107838519555932240437 / 6770688000000000000000000000 : ℚ),
  (76369160371152111975437617 / 1028298240000000000000000000 : ℚ),
  (2974380031259596913932859861 / 41131929600000000000000000000 : ℚ),
  (29069182967883628538383 / 413250000000000000000000 : ℚ)]

/-! One kernel check per knot (bounded kernel caches). -/

theorem tar1653_k0 : checkTariffAt (1653 / 1000) tar1653 0 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k1 : checkTariffAt (1653 / 1000) tar1653 1 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k2 : checkTariffAt (1653 / 1000) tar1653 2 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k3 : checkTariffAt (1653 / 1000) tar1653 3 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k4 : checkTariffAt (1653 / 1000) tar1653 4 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k5 : checkTariffAt (1653 / 1000) tar1653 5 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k6 : checkTariffAt (1653 / 1000) tar1653 6 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k7 : checkTariffAt (1653 / 1000) tar1653 7 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k8 : checkTariffAt (1653 / 1000) tar1653 8 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k9 : checkTariffAt (1653 / 1000) tar1653 9 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k10 : checkTariffAt (1653 / 1000) tar1653 10 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k11 : checkTariffAt (1653 / 1000) tar1653 11 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k12 : checkTariffAt (1653 / 1000) tar1653 12 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k13 : checkTariffAt (1653 / 1000) tar1653 13 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k14 : checkTariffAt (1653 / 1000) tar1653 14 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k15 : checkTariffAt (1653 / 1000) tar1653 15 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k16 : checkTariffAt (1653 / 1000) tar1653 16 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k17 : checkTariffAt (1653 / 1000) tar1653 17 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k18 : checkTariffAt (1653 / 1000) tar1653 18 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k19 : checkTariffAt (1653 / 1000) tar1653 19 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k20 : checkTariffAt (1653 / 1000) tar1653 20 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k21 : checkTariffAt (1653 / 1000) tar1653 21 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k22 : checkTariffAt (1653 / 1000) tar1653 22 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k23 : checkTariffAt (1653 / 1000) tar1653 23 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k24 : checkTariffAt (1653 / 1000) tar1653 24 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k25 : checkTariffAt (1653 / 1000) tar1653 25 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k26 : checkTariffAt (1653 / 1000) tar1653 26 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k27 : checkTariffAt (1653 / 1000) tar1653 27 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k28 : checkTariffAt (1653 / 1000) tar1653 28 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k29 : checkTariffAt (1653 / 1000) tar1653 29 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k30 : checkTariffAt (1653 / 1000) tar1653 30 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k31 : checkTariffAt (1653 / 1000) tar1653 31 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k32 : checkTariffAt (1653 / 1000) tar1653 32 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k33 : checkTariffAt (1653 / 1000) tar1653 33 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k34 : checkTariffAt (1653 / 1000) tar1653 34 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k35 : checkTariffAt (1653 / 1000) tar1653 35 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k36 : checkTariffAt (1653 / 1000) tar1653 36 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k37 : checkTariffAt (1653 / 1000) tar1653 37 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k38 : checkTariffAt (1653 / 1000) tar1653 38 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k39 : checkTariffAt (1653 / 1000) tar1653 39 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k40 : checkTariffAt (1653 / 1000) tar1653 40 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k41 : checkTariffAt (1653 / 1000) tar1653 41 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k42 : checkTariffAt (1653 / 1000) tar1653 42 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k43 : checkTariffAt (1653 / 1000) tar1653 43 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k44 : checkTariffAt (1653 / 1000) tar1653 44 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k45 : checkTariffAt (1653 / 1000) tar1653 45 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k46 : checkTariffAt (1653 / 1000) tar1653 46 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k47 : checkTariffAt (1653 / 1000) tar1653 47 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k48 : checkTariffAt (1653 / 1000) tar1653 48 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k49 : checkTariffAt (1653 / 1000) tar1653 49 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k50 : checkTariffAt (1653 / 1000) tar1653 50 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k51 : checkTariffAt (1653 / 1000) tar1653 51 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k52 : checkTariffAt (1653 / 1000) tar1653 52 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k53 : checkTariffAt (1653 / 1000) tar1653 53 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k54 : checkTariffAt (1653 / 1000) tar1653 54 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k55 : checkTariffAt (1653 / 1000) tar1653 55 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k56 : checkTariffAt (1653 / 1000) tar1653 56 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k57 : checkTariffAt (1653 / 1000) tar1653 57 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k58 : checkTariffAt (1653 / 1000) tar1653 58 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k59 : checkTariffAt (1653 / 1000) tar1653 59 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k60 : checkTariffAt (1653 / 1000) tar1653 60 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k61 : checkTariffAt (1653 / 1000) tar1653 61 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k62 : checkTariffAt (1653 / 1000) tar1653 62 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k63 : checkTariffAt (1653 / 1000) tar1653 63 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k64 : checkTariffAt (1653 / 1000) tar1653 64 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k65 : checkTariffAt (1653 / 1000) tar1653 65 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k66 : checkTariffAt (1653 / 1000) tar1653 66 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k67 : checkTariffAt (1653 / 1000) tar1653 67 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k68 : checkTariffAt (1653 / 1000) tar1653 68 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k69 : checkTariffAt (1653 / 1000) tar1653 69 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k70 : checkTariffAt (1653 / 1000) tar1653 70 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k71 : checkTariffAt (1653 / 1000) tar1653 71 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k72 : checkTariffAt (1653 / 1000) tar1653 72 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k73 : checkTariffAt (1653 / 1000) tar1653 73 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k74 : checkTariffAt (1653 / 1000) tar1653 74 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k75 : checkTariffAt (1653 / 1000) tar1653 75 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k76 : checkTariffAt (1653 / 1000) tar1653 76 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k77 : checkTariffAt (1653 / 1000) tar1653 77 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k78 : checkTariffAt (1653 / 1000) tar1653 78 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k79 : checkTariffAt (1653 / 1000) tar1653 79 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k80 : checkTariffAt (1653 / 1000) tar1653 80 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k81 : checkTariffAt (1653 / 1000) tar1653 81 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k82 : checkTariffAt (1653 / 1000) tar1653 82 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k83 : checkTariffAt (1653 / 1000) tar1653 83 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k84 : checkTariffAt (1653 / 1000) tar1653 84 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k85 : checkTariffAt (1653 / 1000) tar1653 85 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k86 : checkTariffAt (1653 / 1000) tar1653 86 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k87 : checkTariffAt (1653 / 1000) tar1653 87 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k88 : checkTariffAt (1653 / 1000) tar1653 88 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k89 : checkTariffAt (1653 / 1000) tar1653 89 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k90 : checkTariffAt (1653 / 1000) tar1653 90 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k91 : checkTariffAt (1653 / 1000) tar1653 91 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k92 : checkTariffAt (1653 / 1000) tar1653 92 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k93 : checkTariffAt (1653 / 1000) tar1653 93 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k94 : checkTariffAt (1653 / 1000) tar1653 94 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k95 : checkTariffAt (1653 / 1000) tar1653 95 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k96 : checkTariffAt (1653 / 1000) tar1653 96 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k97 : checkTariffAt (1653 / 1000) tar1653 97 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k98 : checkTariffAt (1653 / 1000) tar1653 98 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k99 : checkTariffAt (1653 / 1000) tar1653 99 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k100 : checkTariffAt (1653 / 1000) tar1653 100 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k101 : checkTariffAt (1653 / 1000) tar1653 101 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k102 : checkTariffAt (1653 / 1000) tar1653 102 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k103 : checkTariffAt (1653 / 1000) tar1653 103 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k104 : checkTariffAt (1653 / 1000) tar1653 104 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k105 : checkTariffAt (1653 / 1000) tar1653 105 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k106 : checkTariffAt (1653 / 1000) tar1653 106 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k107 : checkTariffAt (1653 / 1000) tar1653 107 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k108 : checkTariffAt (1653 / 1000) tar1653 108 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k109 : checkTariffAt (1653 / 1000) tar1653 109 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k110 : checkTariffAt (1653 / 1000) tar1653 110 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k111 : checkTariffAt (1653 / 1000) tar1653 111 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k112 : checkTariffAt (1653 / 1000) tar1653 112 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k113 : checkTariffAt (1653 / 1000) tar1653 113 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k114 : checkTariffAt (1653 / 1000) tar1653 114 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k115 : checkTariffAt (1653 / 1000) tar1653 115 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k116 : checkTariffAt (1653 / 1000) tar1653 116 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k117 : checkTariffAt (1653 / 1000) tar1653 117 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k118 : checkTariffAt (1653 / 1000) tar1653 118 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k119 : checkTariffAt (1653 / 1000) tar1653 119 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k120 : checkTariffAt (1653 / 1000) tar1653 120 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k121 : checkTariffAt (1653 / 1000) tar1653 121 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k122 : checkTariffAt (1653 / 1000) tar1653 122 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k123 : checkTariffAt (1653 / 1000) tar1653 123 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k124 : checkTariffAt (1653 / 1000) tar1653 124 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k125 : checkTariffAt (1653 / 1000) tar1653 125 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k126 : checkTariffAt (1653 / 1000) tar1653 126 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k127 : checkTariffAt (1653 / 1000) tar1653 127 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k128 : checkTariffAt (1653 / 1000) tar1653 128 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k129 : checkTariffAt (1653 / 1000) tar1653 129 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k130 : checkTariffAt (1653 / 1000) tar1653 130 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k131 : checkTariffAt (1653 / 1000) tar1653 131 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k132 : checkTariffAt (1653 / 1000) tar1653 132 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k133 : checkTariffAt (1653 / 1000) tar1653 133 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k134 : checkTariffAt (1653 / 1000) tar1653 134 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k135 : checkTariffAt (1653 / 1000) tar1653 135 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k136 : checkTariffAt (1653 / 1000) tar1653 136 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k137 : checkTariffAt (1653 / 1000) tar1653 137 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k138 : checkTariffAt (1653 / 1000) tar1653 138 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k139 : checkTariffAt (1653 / 1000) tar1653 139 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k140 : checkTariffAt (1653 / 1000) tar1653 140 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k141 : checkTariffAt (1653 / 1000) tar1653 141 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k142 : checkTariffAt (1653 / 1000) tar1653 142 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k143 : checkTariffAt (1653 / 1000) tar1653 143 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1653_k144 : checkTariffAt (1653 / 1000) tar1653 144 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)

theorem tar1653_ok : checkTariffs (1653 / 1000) tar1653 = true :=
  checkTariffs_of_at (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append tar1653_k0
    tar1653_k1)
    tar1653_k2)
    tar1653_k3)
    tar1653_k4)
    tar1653_k5)
    tar1653_k6)
    tar1653_k7)
    tar1653_k8)
    tar1653_k9)
    tar1653_k10)
    tar1653_k11)
    tar1653_k12)
    tar1653_k13)
    tar1653_k14)
    tar1653_k15)
    tar1653_k16)
    tar1653_k17)
    tar1653_k18)
    tar1653_k19)
    tar1653_k20)
    tar1653_k21)
    tar1653_k22)
    tar1653_k23)
    tar1653_k24)
    tar1653_k25)
    tar1653_k26)
    tar1653_k27)
    tar1653_k28)
    tar1653_k29)
    tar1653_k30)
    tar1653_k31)
    tar1653_k32)
    tar1653_k33)
    tar1653_k34)
    tar1653_k35)
    tar1653_k36)
    tar1653_k37)
    tar1653_k38)
    tar1653_k39)
    tar1653_k40)
    tar1653_k41)
    tar1653_k42)
    tar1653_k43)
    tar1653_k44)
    tar1653_k45)
    tar1653_k46)
    tar1653_k47)
    tar1653_k48)
    tar1653_k49)
    tar1653_k50)
    tar1653_k51)
    tar1653_k52)
    tar1653_k53)
    tar1653_k54)
    tar1653_k55)
    tar1653_k56)
    tar1653_k57)
    tar1653_k58)
    tar1653_k59)
    tar1653_k60)
    tar1653_k61)
    tar1653_k62)
    tar1653_k63)
    tar1653_k64)
    tar1653_k65)
    tar1653_k66)
    tar1653_k67)
    tar1653_k68)
    tar1653_k69)
    tar1653_k70)
    tar1653_k71)
    tar1653_k72)
    tar1653_k73)
    tar1653_k74)
    tar1653_k75)
    tar1653_k76)
    tar1653_k77)
    tar1653_k78)
    tar1653_k79)
    tar1653_k80)
    tar1653_k81)
    tar1653_k82)
    tar1653_k83)
    tar1653_k84)
    tar1653_k85)
    tar1653_k86)
    tar1653_k87)
    tar1653_k88)
    tar1653_k89)
    tar1653_k90)
    tar1653_k91)
    tar1653_k92)
    tar1653_k93)
    tar1653_k94)
    tar1653_k95)
    tar1653_k96)
    tar1653_k97)
    tar1653_k98)
    tar1653_k99)
    tar1653_k100)
    tar1653_k101)
    tar1653_k102)
    tar1653_k103)
    tar1653_k104)
    tar1653_k105)
    tar1653_k106)
    tar1653_k107)
    tar1653_k108)
    tar1653_k109)
    tar1653_k110)
    tar1653_k111)
    tar1653_k112)
    tar1653_k113)
    tar1653_k114)
    tar1653_k115)
    tar1653_k116)
    tar1653_k117)
    tar1653_k118)
    tar1653_k119)
    tar1653_k120)
    tar1653_k121)
    tar1653_k122)
    tar1653_k123)
    tar1653_k124)
    tar1653_k125)
    tar1653_k126)
    tar1653_k127)
    tar1653_k128)
    tar1653_k129)
    tar1653_k130)
    tar1653_k131)
    tar1653_k132)
    tar1653_k133)
    tar1653_k134)
    tar1653_k135)
    tar1653_k136)
    tar1653_k137)
    tar1653_k138)
    tar1653_k139)
    tar1653_k140)
    tar1653_k141)
    tar1653_k142)
    tar1653_k143)
    tar1653_k144)

end Selector

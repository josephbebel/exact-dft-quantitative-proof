-- Tariff table `tar1669`: the values `tariff (κ/144) (1669/1000)` for `κ ≤ 144`. Each knot is a
-- separate `decide +kernel` check through `checkTariffAt_of_fast`; `tar1669_ok` combines them.
import Submission.Selector.PriceFast

namespace Selector

/-- Tariffs at the knots `κ/144`, `κ ≤ 144`, for `γ = 1669/1000`. -/
def tar1669 : List ℚ := [
  (-71583 / 250000000000000000 : ℚ),
  (10291308221144768389738039249 / 2491803648000000000000000000000 : ℚ),
  (340487385150817037103849683 / 41530060800000000000000000000 : ℚ),
  (225287669093378848911903991 / 18457804800000000000000000000 : ℚ),
  (1257660498985895489596273649 / 77868864000000000000000000000 : ℚ),
  (6656428869596038164154286519 / 332240486400000000000000000000 : ℚ),
  (110089201577283896832224341 / 4614451200000000000000000000 : ℚ),
  (6882010514232266107829136239 / 249180364800000000000000000000 : ℚ),
  (762101150869963845921463 / 24334020000000000000000000 : ℚ),
  (119486254643718406823276653 / 3418112000000000000000000000 : ℚ),
  (4800962164945284976541099093 / 124590182400000000000000000000 : ℚ),
  (104780641690954394423833848313 / 2491803648000000000000000000000 : ℚ),
  (38885420995439742408207 / 854528000000000000000000 : ℚ),
  (1218472137675467601078375269 / 24918036480000000000000000000 : ℚ),
  (2169214542469652518766078383 / 41530060800000000000000000000 : ℚ),
  (32015540745250516410582491 / 576806400000000000000000000 : ℚ),
  (3572028704603698199159159 / 60835050000000000000000000 : ℚ),
  (856459236870663689561048141 / 13843353600000000000000000000 : ℚ),
  (5550911071897740510625677 / 85452800000000000000000000 : ℚ),
  (37648079470161236126290479587 / 553734144000000000000000000000 : ℚ),
  (1105115018975334332238077837 / 15573772800000000000000000000 : ℚ),
  (284060324035401684395523859 / 3845376000000000000000000000 : ℚ),
  (637249412826049467026140883 / 8306012160000000000000000000 : ℚ),
  (4402889520915257397324988679 / 55373414400000000000000000000 : ℚ),
  (7412367828363581393911073 / 90126000000000000000000000 : ℚ),
  (1880858983291178533675944061 / 22149365760000000000000000000 : ℚ),
  (27263621981855318833568117783 / 311475456000000000000000000000 : ℚ),
  (30792134661647465833391109 / 341811200000000000000000000 : ℚ),
  (1441838785610569502431264079 / 15573772800000000000000000000 : ℚ),
  (26307570843424339780916116133 / 276867072000000000000000000000 : ℚ),
  (449438896153624493867008991 / 4614451200000000000000000000 : ℚ),
  (248481367879526186541061441123 / 2491803648000000000000000000000 : ℚ),
  (6204145728126420562216529 / 60835050000000000000000000 : ℚ),
  (3846206267354023939194925297 / 36915609600000000000000000000 : ℚ),
  (16560832593929877372856708481 / 155737728000000000000000000000 : ℚ),
  (108074252621834553950129138059 / 996721459200000000000000000000 : ℚ),
  (11799403965105426664656901 / 106816000000000000000000000 : ℚ),
  (249054730215845968665440861 / 2214936576000000000000000000 : ℚ),
  (1424882656424340098427571691 / 12459018240000000000000000000 : ℚ),
  (794587275509353606492022981 / 6836224000000000000000000000 : ℚ),
  (76598662624289302992114029 / 648907200000000000000000000 : ℚ),
  (99504217981919437828125884587 / 830601216000000000000000000000 : ℚ),
  (140161647668950800573639767 / 1153612800000000000000000000 : ℚ),
  (24547929721139987850185082263 / 199344291840000000000000000000 : ℚ),
  (80940962660651430576515369 / 648907200000000000000000000 : ℚ),
  (5395103772964430974887799 / 42726400000000000000000000 : ℚ),
  (79584341997055848625790876161 / 622950912000000000000000000000 : ℚ),
  (128759534722235438138861592551 / 996721459200000000000000000000 : ℚ),
  (588338510310342355468439 / 4506300000000000000000000 : ℚ),
  (657249322487116875296848313249 / 4983607296000000000000000000000 : ℚ),
  (3317906594520880710502601393 / 24918036480000000000000000000 : ℚ),
  (24801962598803148477175122947 / 184578048000000000000000000000 : ℚ),
  (703610451090384565038066139 / 5191257600000000000000000000 : ℚ),
  (34051108242896512554294234227 / 249180364800000000000000000000 : ℚ),
  (14710286412139716131439473 / 106816000000000000000000000 : ℚ),
  (138274132709609824652776478473 / 996721459200000000000000000000 : ℚ),
  (453233438921099708053572343 / 3244536000000000000000000000 : ℚ),
  (38447879945966193039534471 / 273448960000000000000000000 : ℚ),
  (1175017706231066868868512757 / 8306012160000000000000000000 : ℚ),
  (709062424851173935170282742097 / 4983607296000000000000000000000 : ℚ),
  (41254042768544031627381983 / 288403200000000000000000000 : ℚ),
  (716434785562918630061959181353 / 4983607296000000000000000000000 : ℚ),
  (179939769658782604811065819 / 1245901824000000000000000000 : ℚ),
  (1586490264624816738653563 / 10937958400000000000000000 : ℚ),
  (44292805933942049659551181 / 304175250000000000000000000 : ℚ),
  (36415355544271065806640780113 / 249180364800000000000000000000 : ℚ),
  (1691407153239203813760686509 / 11536128000000000000000000000 : ℚ),
  (146567522060223538104539221013 / 996721459200000000000000000000 : ℚ),
  (191343287107028995231172581 / 1297814400000000000000000000 : ℚ),
  (2272999039669546268885704519 / 15381504000000000000000000000 : ℚ),
  (18447999541885290732717685259 / 124590182400000000000000000000 : ℚ),
  (82129453653996139430435301109 / 553734144000000000000000000000 : ℚ),
  (39662046868901231073879 / 267040000000000000000000 : ℚ),
  (5488842096268841651762830997 / 36915609600000000000000000000 : ℚ),
  (1931201012779380620761085587 / 12978144000000000000000000000 : ℚ),
  (4293712477663207074152747 / 28840320000000000000000000 : ℚ),
  (483146280281147504035576933 / 3244536000000000000000000000 : ℚ),
  (148412145641858009237241552941 / 996721459200000000000000000000 : ℚ),
  (228950517059540068650515789 / 1538150400000000000000000000 : ℚ),
  (49422104472440861586498279049 / 332240486400000000000000000000 : ℚ),
  (36164963275316501597619041 / 243340200000000000000000000 : ℚ),
  (202958125165164639671138679 / 1367244800000000000000000000 : ℚ),
  (85498307243091528035406799 / 576806400000000000000000000 : ℚ),
  (147485905756123823228727693319 / 996721459200000000000000000000 : ℚ),
  (42590097662050990805208683 / 288403200000000000000000000 : ℚ),
  (16317544717452494067796277417 / 110746828800000000000000000000 : ℚ),
  (91553683263825486029656654619 / 622950912000000000000000000000 : ℚ),
  (1082042687322207491790139507 / 7383121920000000000000000000 : ℚ),
  (28442953977011546822056787 / 194672160000000000000000000 : ℚ),
  (30238081520631076945277360557 / 207650304000000000000000000000 : ℚ),
  (96866411221505934460297 / 667600000000000000000000 : ℚ),
  (720311474721483347694103831853 / 4983607296000000000000000000000 : ℚ),
  (2241683724801564071209273337 / 15573772800000000000000000000 : ℚ),
  (2645140379799832955986849669 / 18457804800000000000000000000 : ℚ),
  (88857608893140629746111177757 / 622950912000000000000000000000 : ℚ),
  (11789329346309557723804364383 / 83060121600000000000000000000 : ℚ),
  (1590726798934319392692431 / 11265750000000000000000000 : ℚ),
  (139968709097223848233772443193 / 996721459200000000000000000000 : ℚ),
  (1449651157916571056801374637 / 10382515200000000000000000000 : ℚ),
  (948773274321831680241130859 / 6836224000000000000000000000 : ℚ),
  (214785962274080643806524943 / 1557377280000000000000000000 : ℚ),
  (682812689439757677737930276683 / 4983607296000000000000000000000 : ℚ),
  (104652868893456469776927077 / 769075200000000000000000000 : ℚ),
  (5611090176131024504620283813 / 41530060800000000000000000000 : ℚ),
  (1305381672073415204583436087 / 9733608000000000000000000000 : ℚ),
  (2456394093573483994443379409 / 18457804800000000000000000000 : ℚ),
  (913813630138693494168928489 / 6921676800000000000000000000 : ℚ),
  (43501044091526863001700252793 / 332240486400000000000000000000 : ℚ),
  (2773225149627975529632481 / 21363200000000000000000000 : ℚ),
  (641214727344124445669044042219 / 4983607296000000000000000000000 : ℚ),
  (5294566316200365232178771453 / 41530060800000000000000000000 : ℚ),
  (215822925909108436392484557 / 1709056000000000000000000000 : ℚ),
  (405723828386114875420481 / 3244536000000000000000000 : ℚ),
  (8225418505655564530372519447 / 66448097280000000000000000000 : ℚ),
  (314035695756922903359853279 / 2563584000000000000000000000 : ℚ),
  (1887283704800512168461728209 / 15573772800000000000000000000 : ℚ),
  (1555324299945928188289292029 / 12978144000000000000000000000 : ℚ),
  (80991575673089124229169687 / 683622400000000000000000000 : ℚ),
  (7293561273297857290906883477 / 62295091200000000000000000000 : ℚ),
  (576415419254025113296823086421 / 4983607296000000000000000000000 : ℚ),
  (152505056609320920886079 / 1335200000000000000000000 : ℚ),
  (140476698078341849502293420359 / 1245901824000000000000000000000 : ℚ),
  (2772357471873500900422268159 / 24918036480000000000000000000 : ℚ),
  (4051245119498409500918976967 / 36915609600000000000000000000 : ℚ),
  (468097643840911458674625989 / 4326048000000000000000000000 : ℚ),
  (4251716583637542423018263071 / 39868858368000000000000000000 : ℚ),
  (44887537668218696277390057 / 427264000000000000000000000 : ℚ),
  (51556136291180296524282720073 / 498360729600000000000000000000 : ℚ),
  (6194406896707521569679037 / 60835050000000000000000000 : ℚ),
  (18489757415419026492891325397 / 184578048000000000000000000000 : ℚ),
  (818160210751953918221289547 / 8306012160000000000000000000 : ℚ),
  (30154105285976582376529996949 / 311475456000000000000000000000 : ℚ),
  (5485346741263480859293849 / 57680640000000000000000000 : ℚ),
  (93060554555007895269763312519 / 996721459200000000000000000000 : ℚ),
  (760956571735332547720203539 / 8306012160000000000000000000 : ℚ),
  (61419653687004995487119753 / 683622400000000000000000000 : ℚ),
  (857090950159691239855255457 / 9733608000000000000000000000 : ℚ),
  (134318626095338483493029849 / 1557377280000000000000000000 : ℚ),
  (77910771104223568625264437 / 922890240000000000000000000 : ℚ),
  (137176005208542187236104373703 / 1661202432000000000000000000000 : ℚ),
  (419011371271273027570642037 / 5191257600000000000000000000 : ℚ),
  (14551430160180335786371255963 / 184578048000000000000000000000 : ℚ),
  (4793035590750451379820391181 / 62295091200000000000000000000 : ℚ),
  (74783068596507817649351133389 / 996721459200000000000000000000 : ℚ),
  (122005951462002937355741 / 1669000000000000000000000 : ℚ)]

/-! One kernel check per knot (bounded kernel caches). -/

theorem tar1669_k0 : checkTariffAt (1669 / 1000) tar1669 0 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k1 : checkTariffAt (1669 / 1000) tar1669 1 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k2 : checkTariffAt (1669 / 1000) tar1669 2 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k3 : checkTariffAt (1669 / 1000) tar1669 3 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k4 : checkTariffAt (1669 / 1000) tar1669 4 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k5 : checkTariffAt (1669 / 1000) tar1669 5 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k6 : checkTariffAt (1669 / 1000) tar1669 6 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k7 : checkTariffAt (1669 / 1000) tar1669 7 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k8 : checkTariffAt (1669 / 1000) tar1669 8 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k9 : checkTariffAt (1669 / 1000) tar1669 9 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k10 : checkTariffAt (1669 / 1000) tar1669 10 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k11 : checkTariffAt (1669 / 1000) tar1669 11 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k12 : checkTariffAt (1669 / 1000) tar1669 12 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k13 : checkTariffAt (1669 / 1000) tar1669 13 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k14 : checkTariffAt (1669 / 1000) tar1669 14 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k15 : checkTariffAt (1669 / 1000) tar1669 15 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k16 : checkTariffAt (1669 / 1000) tar1669 16 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k17 : checkTariffAt (1669 / 1000) tar1669 17 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k18 : checkTariffAt (1669 / 1000) tar1669 18 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k19 : checkTariffAt (1669 / 1000) tar1669 19 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k20 : checkTariffAt (1669 / 1000) tar1669 20 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k21 : checkTariffAt (1669 / 1000) tar1669 21 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k22 : checkTariffAt (1669 / 1000) tar1669 22 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k23 : checkTariffAt (1669 / 1000) tar1669 23 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k24 : checkTariffAt (1669 / 1000) tar1669 24 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k25 : checkTariffAt (1669 / 1000) tar1669 25 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k26 : checkTariffAt (1669 / 1000) tar1669 26 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k27 : checkTariffAt (1669 / 1000) tar1669 27 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k28 : checkTariffAt (1669 / 1000) tar1669 28 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k29 : checkTariffAt (1669 / 1000) tar1669 29 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k30 : checkTariffAt (1669 / 1000) tar1669 30 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k31 : checkTariffAt (1669 / 1000) tar1669 31 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k32 : checkTariffAt (1669 / 1000) tar1669 32 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k33 : checkTariffAt (1669 / 1000) tar1669 33 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k34 : checkTariffAt (1669 / 1000) tar1669 34 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k35 : checkTariffAt (1669 / 1000) tar1669 35 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k36 : checkTariffAt (1669 / 1000) tar1669 36 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k37 : checkTariffAt (1669 / 1000) tar1669 37 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k38 : checkTariffAt (1669 / 1000) tar1669 38 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k39 : checkTariffAt (1669 / 1000) tar1669 39 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k40 : checkTariffAt (1669 / 1000) tar1669 40 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k41 : checkTariffAt (1669 / 1000) tar1669 41 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k42 : checkTariffAt (1669 / 1000) tar1669 42 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k43 : checkTariffAt (1669 / 1000) tar1669 43 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k44 : checkTariffAt (1669 / 1000) tar1669 44 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k45 : checkTariffAt (1669 / 1000) tar1669 45 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k46 : checkTariffAt (1669 / 1000) tar1669 46 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k47 : checkTariffAt (1669 / 1000) tar1669 47 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k48 : checkTariffAt (1669 / 1000) tar1669 48 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k49 : checkTariffAt (1669 / 1000) tar1669 49 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k50 : checkTariffAt (1669 / 1000) tar1669 50 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k51 : checkTariffAt (1669 / 1000) tar1669 51 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k52 : checkTariffAt (1669 / 1000) tar1669 52 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k53 : checkTariffAt (1669 / 1000) tar1669 53 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k54 : checkTariffAt (1669 / 1000) tar1669 54 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k55 : checkTariffAt (1669 / 1000) tar1669 55 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k56 : checkTariffAt (1669 / 1000) tar1669 56 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k57 : checkTariffAt (1669 / 1000) tar1669 57 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k58 : checkTariffAt (1669 / 1000) tar1669 58 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k59 : checkTariffAt (1669 / 1000) tar1669 59 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k60 : checkTariffAt (1669 / 1000) tar1669 60 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k61 : checkTariffAt (1669 / 1000) tar1669 61 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k62 : checkTariffAt (1669 / 1000) tar1669 62 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k63 : checkTariffAt (1669 / 1000) tar1669 63 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k64 : checkTariffAt (1669 / 1000) tar1669 64 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k65 : checkTariffAt (1669 / 1000) tar1669 65 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k66 : checkTariffAt (1669 / 1000) tar1669 66 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k67 : checkTariffAt (1669 / 1000) tar1669 67 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k68 : checkTariffAt (1669 / 1000) tar1669 68 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k69 : checkTariffAt (1669 / 1000) tar1669 69 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k70 : checkTariffAt (1669 / 1000) tar1669 70 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k71 : checkTariffAt (1669 / 1000) tar1669 71 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k72 : checkTariffAt (1669 / 1000) tar1669 72 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k73 : checkTariffAt (1669 / 1000) tar1669 73 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k74 : checkTariffAt (1669 / 1000) tar1669 74 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k75 : checkTariffAt (1669 / 1000) tar1669 75 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k76 : checkTariffAt (1669 / 1000) tar1669 76 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k77 : checkTariffAt (1669 / 1000) tar1669 77 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k78 : checkTariffAt (1669 / 1000) tar1669 78 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k79 : checkTariffAt (1669 / 1000) tar1669 79 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k80 : checkTariffAt (1669 / 1000) tar1669 80 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k81 : checkTariffAt (1669 / 1000) tar1669 81 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k82 : checkTariffAt (1669 / 1000) tar1669 82 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k83 : checkTariffAt (1669 / 1000) tar1669 83 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k84 : checkTariffAt (1669 / 1000) tar1669 84 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k85 : checkTariffAt (1669 / 1000) tar1669 85 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k86 : checkTariffAt (1669 / 1000) tar1669 86 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k87 : checkTariffAt (1669 / 1000) tar1669 87 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k88 : checkTariffAt (1669 / 1000) tar1669 88 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k89 : checkTariffAt (1669 / 1000) tar1669 89 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k90 : checkTariffAt (1669 / 1000) tar1669 90 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k91 : checkTariffAt (1669 / 1000) tar1669 91 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k92 : checkTariffAt (1669 / 1000) tar1669 92 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k93 : checkTariffAt (1669 / 1000) tar1669 93 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k94 : checkTariffAt (1669 / 1000) tar1669 94 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k95 : checkTariffAt (1669 / 1000) tar1669 95 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k96 : checkTariffAt (1669 / 1000) tar1669 96 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k97 : checkTariffAt (1669 / 1000) tar1669 97 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k98 : checkTariffAt (1669 / 1000) tar1669 98 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k99 : checkTariffAt (1669 / 1000) tar1669 99 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k100 : checkTariffAt (1669 / 1000) tar1669 100 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k101 : checkTariffAt (1669 / 1000) tar1669 101 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k102 : checkTariffAt (1669 / 1000) tar1669 102 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k103 : checkTariffAt (1669 / 1000) tar1669 103 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k104 : checkTariffAt (1669 / 1000) tar1669 104 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k105 : checkTariffAt (1669 / 1000) tar1669 105 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k106 : checkTariffAt (1669 / 1000) tar1669 106 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k107 : checkTariffAt (1669 / 1000) tar1669 107 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k108 : checkTariffAt (1669 / 1000) tar1669 108 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k109 : checkTariffAt (1669 / 1000) tar1669 109 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k110 : checkTariffAt (1669 / 1000) tar1669 110 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k111 : checkTariffAt (1669 / 1000) tar1669 111 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k112 : checkTariffAt (1669 / 1000) tar1669 112 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k113 : checkTariffAt (1669 / 1000) tar1669 113 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k114 : checkTariffAt (1669 / 1000) tar1669 114 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k115 : checkTariffAt (1669 / 1000) tar1669 115 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k116 : checkTariffAt (1669 / 1000) tar1669 116 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k117 : checkTariffAt (1669 / 1000) tar1669 117 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k118 : checkTariffAt (1669 / 1000) tar1669 118 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k119 : checkTariffAt (1669 / 1000) tar1669 119 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k120 : checkTariffAt (1669 / 1000) tar1669 120 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k121 : checkTariffAt (1669 / 1000) tar1669 121 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k122 : checkTariffAt (1669 / 1000) tar1669 122 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k123 : checkTariffAt (1669 / 1000) tar1669 123 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k124 : checkTariffAt (1669 / 1000) tar1669 124 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k125 : checkTariffAt (1669 / 1000) tar1669 125 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k126 : checkTariffAt (1669 / 1000) tar1669 126 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k127 : checkTariffAt (1669 / 1000) tar1669 127 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k128 : checkTariffAt (1669 / 1000) tar1669 128 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k129 : checkTariffAt (1669 / 1000) tar1669 129 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k130 : checkTariffAt (1669 / 1000) tar1669 130 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k131 : checkTariffAt (1669 / 1000) tar1669 131 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k132 : checkTariffAt (1669 / 1000) tar1669 132 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k133 : checkTariffAt (1669 / 1000) tar1669 133 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k134 : checkTariffAt (1669 / 1000) tar1669 134 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k135 : checkTariffAt (1669 / 1000) tar1669 135 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k136 : checkTariffAt (1669 / 1000) tar1669 136 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k137 : checkTariffAt (1669 / 1000) tar1669 137 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k138 : checkTariffAt (1669 / 1000) tar1669 138 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k139 : checkTariffAt (1669 / 1000) tar1669 139 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k140 : checkTariffAt (1669 / 1000) tar1669 140 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k141 : checkTariffAt (1669 / 1000) tar1669 141 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k142 : checkTariffAt (1669 / 1000) tar1669 142 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k143 : checkTariffAt (1669 / 1000) tar1669 143 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1669_k144 : checkTariffAt (1669 / 1000) tar1669 144 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)

theorem tar1669_ok : checkTariffs (1669 / 1000) tar1669 = true :=
  checkTariffs_of_at (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append tar1669_k0
    tar1669_k1)
    tar1669_k2)
    tar1669_k3)
    tar1669_k4)
    tar1669_k5)
    tar1669_k6)
    tar1669_k7)
    tar1669_k8)
    tar1669_k9)
    tar1669_k10)
    tar1669_k11)
    tar1669_k12)
    tar1669_k13)
    tar1669_k14)
    tar1669_k15)
    tar1669_k16)
    tar1669_k17)
    tar1669_k18)
    tar1669_k19)
    tar1669_k20)
    tar1669_k21)
    tar1669_k22)
    tar1669_k23)
    tar1669_k24)
    tar1669_k25)
    tar1669_k26)
    tar1669_k27)
    tar1669_k28)
    tar1669_k29)
    tar1669_k30)
    tar1669_k31)
    tar1669_k32)
    tar1669_k33)
    tar1669_k34)
    tar1669_k35)
    tar1669_k36)
    tar1669_k37)
    tar1669_k38)
    tar1669_k39)
    tar1669_k40)
    tar1669_k41)
    tar1669_k42)
    tar1669_k43)
    tar1669_k44)
    tar1669_k45)
    tar1669_k46)
    tar1669_k47)
    tar1669_k48)
    tar1669_k49)
    tar1669_k50)
    tar1669_k51)
    tar1669_k52)
    tar1669_k53)
    tar1669_k54)
    tar1669_k55)
    tar1669_k56)
    tar1669_k57)
    tar1669_k58)
    tar1669_k59)
    tar1669_k60)
    tar1669_k61)
    tar1669_k62)
    tar1669_k63)
    tar1669_k64)
    tar1669_k65)
    tar1669_k66)
    tar1669_k67)
    tar1669_k68)
    tar1669_k69)
    tar1669_k70)
    tar1669_k71)
    tar1669_k72)
    tar1669_k73)
    tar1669_k74)
    tar1669_k75)
    tar1669_k76)
    tar1669_k77)
    tar1669_k78)
    tar1669_k79)
    tar1669_k80)
    tar1669_k81)
    tar1669_k82)
    tar1669_k83)
    tar1669_k84)
    tar1669_k85)
    tar1669_k86)
    tar1669_k87)
    tar1669_k88)
    tar1669_k89)
    tar1669_k90)
    tar1669_k91)
    tar1669_k92)
    tar1669_k93)
    tar1669_k94)
    tar1669_k95)
    tar1669_k96)
    tar1669_k97)
    tar1669_k98)
    tar1669_k99)
    tar1669_k100)
    tar1669_k101)
    tar1669_k102)
    tar1669_k103)
    tar1669_k104)
    tar1669_k105)
    tar1669_k106)
    tar1669_k107)
    tar1669_k108)
    tar1669_k109)
    tar1669_k110)
    tar1669_k111)
    tar1669_k112)
    tar1669_k113)
    tar1669_k114)
    tar1669_k115)
    tar1669_k116)
    tar1669_k117)
    tar1669_k118)
    tar1669_k119)
    tar1669_k120)
    tar1669_k121)
    tar1669_k122)
    tar1669_k123)
    tar1669_k124)
    tar1669_k125)
    tar1669_k126)
    tar1669_k127)
    tar1669_k128)
    tar1669_k129)
    tar1669_k130)
    tar1669_k131)
    tar1669_k132)
    tar1669_k133)
    tar1669_k134)
    tar1669_k135)
    tar1669_k136)
    tar1669_k137)
    tar1669_k138)
    tar1669_k139)
    tar1669_k140)
    tar1669_k141)
    tar1669_k142)
    tar1669_k143)
    tar1669_k144)

end Selector

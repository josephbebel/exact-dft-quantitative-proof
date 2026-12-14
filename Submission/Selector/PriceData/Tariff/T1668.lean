-- Tariff table `tar1668`: the values `tariff (κ/144) (1668/1000)` for `κ ≤ 144`. Each knot is a
-- separate `decide +kernel` check through `checkTariffAt_of_fast`; `tar1668_ok` combines them.
import Submission.Selector.PriceFast

namespace Selector

/-- Tariffs at the knots `κ/144`, `κ ≤ 144`, for `γ = 1668/1000`. -/
def tar1668 : List ℚ := [
  (-71583 / 250000000000000000 : ℚ),
  (1715210374009196306579828087 / 415051776000000000000000000000 : ℚ),
  (3404843203047827402477999 / 415051776000000000000000000 : ℚ),
  (3754743412563367306971473 / 307445760000000000000000000 : ℚ),
  (20960625362656724473701551 / 1297036800000000000000000000 : ℚ),
  (416017233352151029691808887 / 20752588800000000000000000000 : ℚ),
  (358353320222898243288353 / 15012000000000000000000000 : ℚ),
  (1146964263830318558569396193 / 41505177600000000000000000000 : ℚ),
  (1016096633173931510734381 / 32425920000000000000000000 : ℚ),
  (29870289888299398472617301 / 854016000000000000000000000 : ℚ),
  (8334605954364241348481347 / 216172800000000000000000000 : ℚ),
  (17462516743696771964174849713 / 415051776000000000000000000000 : ℚ),
  (218717781841914398925221 / 4803840000000000000000000 : ℚ),
  (270754414697829697353792313 / 5534023680000000000000000000 : ℚ),
  (2711331642793514574948534953 / 51881472000000000000000000000 : ℚ),
  (34147374657521113950799799 / 614891520000000000000000000 : ℚ),
  (110239004791105229228453 / 1876500000000000000000000 : ℚ),
  (8920688708503948002839801 / 144115200000000000000000000 : ℚ),
  (555040562748458656816117 / 8540160000000000000000000 : ℚ),
  (28233325947970508813608514167 / 415051776000000000000000000000 : ℚ),
  (92083464803155055022263309 / 1297036800000000000000000000 : ℚ),
  (284029484312616678002011573 / 3843072000000000000000000000 : ℚ),
  (79647050853934122515596573 / 1037629440000000000000000000 : ℚ),
  (6603537519711957171646263901 / 83010355200000000000000000000 : ℚ),
  (154404748379542942639507 / 1876500000000000000000000 : ℚ),
  (1410456557292289254230670739 / 16602071040000000000000000000 : ℚ),
  (1514434564780226660028273191 / 17293824000000000000000000000 : ℚ),
  (10262548537400654046533153 / 113868800000000000000000000 : ℚ),
  (60067467349390227296142943 / 648518400000000000000000000 : ℚ),
  (1461299520109421888195201891 / 15372288000000000000000000000 : ℚ),
  (37447041190901133128784859 / 384307200000000000000000000 : ℚ),
  (3450535454807902429018263517 / 34587648000000000000000000000 : ℚ),
  (57435501730499474909809 / 562950000000000000000000 : ℚ),
  (320457538597075402504599839 / 3074457600000000000000000000 : ℚ),
  (5519211317550363467554378099 / 51881472000000000000000000000 : ℚ),
  (100048710906991790251958669 / 922337280000000000000000000 : ℚ),
  (29492388809402428719247 / 266880000000000000000000 : ℚ),
  (31125153214482583284409291 / 276701184000000000000000000 : ℚ),
  (79142553980775405448972367 / 691752960000000000000000000 : ℚ),
  (446852642977794863850569209 / 3843072000000000000000000000 : ℚ),
  (3829023907740488701809217 / 32425920000000000000000000 : ℚ),
  (49739913483680177129051801359 / 415051776000000000000000000000 : ℚ),
  (15569576998120509917308579 / 128102400000000000000000000 : ℚ),
  (10225635570978129791513737693 / 83010355200000000000000000000 : ℚ),
  (3596408657531076260639743 / 28823040000000000000000000 : ℚ),
  (10787217712480433734140997 / 85401600000000000000000000 : ℚ),
  (1657534010672936688326694949 / 12970368000000000000000000000 : ℚ),
  (27934399850861400939180551 / 216172800000000000000000000 : ℚ),
  (98026783928788372429897 / 750600000000000000000000 : ℚ),
  (54753752688304918735509105193 / 415051776000000000000000000000 : ℚ),
  (368538483259833325187437 / 2767011840000000000000000 : ℚ),
  (1033075735102851540720835051 / 7686144000000000000000000000 : ℚ),
  (58614422840085092854170377 / 432345600000000000000000000 : ℚ),
  (3782145634268657656251840461 / 27670118400000000000000000000 : ℚ),
  (2450842354779046872991911 / 17792000000000000000000000 : ℚ),
  (3839546022982558718081132219 / 27670118400000000000000000000 : ℚ),
  (56632961281368574055496937 / 405324000000000000000000000 : ℚ),
  (86474497985742966414400651 / 614891520000000000000000000 : ℚ),
  (91762098169655851233056297 / 648518400000000000000000000 : ℚ),
  (59064674936974613153066625631 / 415051776000000000000000000000 : ℚ),
  (1718207069888737422283561 / 12009600000000000000000000 : ℚ),
  (29838791095816752279269483759 / 207525888000000000000000000000 : ℚ),
  (14988467230119710717932939 / 103762944000000000000000000 : ℚ),
  (1982230588726064969798369 / 13664256000000000000000000 : ℚ),
  (184469288890719798895439 / 1266637500000000000000000 : ℚ),
  (4044263741656375728028801033 / 27670118400000000000000000000 : ℚ),
  (56353327455533303777856401 / 384307200000000000000000000 : ℚ),
  (6103997105673786315077090203 / 41505177600000000000000000000 : ℚ),
  (191247659929455647507745191 / 1297036800000000000000000000 : ℚ),
  (2271836953717501759638794441 / 15372288000000000000000000000 : ℚ),
  (1536529384048414854953517713 / 10376294400000000000000000000 : ℚ),
  (1026069156683522319476269681 / 6917529600000000000000000000 : ℚ),
  (99100897009833600574469 / 667200000000000000000000 : ℚ),
  (1371443378844983226222688447 / 9223372800000000000000000000 : ℚ),
  (154407787565407037167537799 / 1037629440000000000000000000 : ℚ),
  (91545693453627307876917371 / 614891520000000000000000000 : ℚ),
  (96571570189878439564399639 / 648518400000000000000000000 : ℚ),
  (6180066978525536275300703803 / 41505177600000000000000000000 : ℚ),
  (9533658548914126759002667 / 64051200000000000000000000 : ℚ),
  (20579429308405339909492051633 / 138350592000000000000000000000 : ℚ),
  (1505893113787330178289857 / 10133100000000000000000000 : ℚ),
  (42254842507124597047149903 / 284672000000000000000000000 : ℚ),
  (384481215510978116931799103 / 2594073600000000000000000000 : ℚ),
  (12281971158739489764001751263 / 83010355200000000000000000000 : ℚ),
  (17733309053094272778261839 / 120096000000000000000000000 : ℚ),
  (12229309468732512523460304041 / 83010355200000000000000000000 : ℚ),
  (2541280071249290346321553423 / 17293824000000000000000000000 : ℚ),
  (36040895682919310549111 / 245956608000000000000000 : ℚ),
  (1184210722302823251563417 / 8106480000000000000000000 : ℚ),
  (15107156673663041716443385031 / 103762944000000000000000000000 : ℚ),
  (6194475006476727675657637 / 42700800000000000000000000 : ℚ),
  (59976772539664170363481371779 / 415051776000000000000000000000 : ℚ),
  (2333133810080726268550751 / 16212960000000000000000000 : ℚ),
  (220240105187279344765806031 / 1537228800000000000000000000 : ℚ),
  (7398344170975670673445604261 / 51881472000000000000000000000 : ℚ),
  (11778834509722217687116835831 / 83010355200000000000000000000 : ℚ),
  (66220045178589333401927 / 469125000000000000000000 : ℚ),
  (11653236230859501576391137193 / 83010355200000000000000000000 : ℚ),
  (724138923507401329561171711 / 5188147200000000000000000000 : ℚ),
  (118481949319221881199747439 / 854016000000000000000000000 : ℚ),
  (17881153953094273012270939 / 129703680000000000000000000 : ℚ),
  (1136873609172702998785524197 / 8301035520000000000000000000 : ℚ),
  (4356046389864130516075651 / 32025600000000000000000000 : ℚ),
  (11210380997409862661891286089 / 83010355200000000000000000000 : ℚ),
  (108665002914699614942448583 / 810648000000000000000000000 : ℚ),
  (204475037230099160644916231 / 1537228800000000000000000000 : ℚ),
  (6845926197750395766873930493 / 51881472000000000000000000000 : ℚ),
  (2172563942764701229313799211 / 16602071040000000000000000000 : ℚ),
  (230832026115348144230273 / 1779200000000000000000000 : ℚ),
  (53370766602655076793008500363 / 415051776000000000000000000000 : ℚ),
  (661013503826026354696817923 / 5188147200000000000000000000 : ℚ),
  (484996321708813357113553199 / 3843072000000000000000000000 : ℚ),
  (506508788864054905364141 / 4053240000000000000000000 : ℚ),
  (2053677501438711335503600163 / 16602071040000000000000000000 : ℚ),
  (9408533404695521493922507 / 76861440000000000000000000 : ℚ),
  (31411933082232003868058093 / 259407360000000000000000000 : ℚ),
  (64715024734461028863854219 / 540432000000000000000000000 : ℚ),
  (40438174323864502941983729 / 341606400000000000000000000 : ℚ),
  (1213824599213911449773083871 / 10376294400000000000000000000 : ℚ),
  (1918524299308949284683882901 / 16602071040000000000000000000 : ℚ),
  (22840911314627915361431 / 200160000000000000000000 : ℚ),
  (1870102533389955363930370597 / 16602071040000000000000000000 : ℚ),
  (57665270537741625616239941 / 518814720000000000000000000 : ℚ),
  (112350697202870670793705091 / 1024819200000000000000000000 : ℚ),
  (700971403803841957823354651 / 6485184000000000000000000000 : ℚ),
  (22106393432661054374975923 / 207525888000000000000000000 : ℚ),
  (11202170971578299116249091 / 106752000000000000000000000 : ℚ),
  (8577217610669640464380621259 / 83010355200000000000000000000 : ℚ),
  (5152476157914948778939 / 50665500000000000000000 : ℚ),
  (256315961586208216193879281 / 2562048000000000000000000000 : ℚ),
  (510356821638783189235223677 / 5188147200000000000000000000 : ℚ),
  (5015664775485977775582777599 / 51881472000000000000000000000 : ℚ),
  (2280882875864205208584319 / 24019200000000000000000000 : ℚ),
  (3869371153872661250625565789 / 41505177600000000000000000000 : ℚ),
  (2372852243531532036661550773 / 25940736000000000000000000000 : ℚ),
  (10213876474029311391778609 / 113868800000000000000000000 : ℚ),
  (11876853151708980863251037 / 135108000000000000000000000 : ℚ),
  (1429364971610070074637826873 / 16602071040000000000000000000 : ℚ),
  (539737996245462489807173 / 6405120000000000000000000 : ℚ),
  (16406970671677396416669889 / 199065600000000000000000000 : ℚ),
  (34827922829964727820001947 / 432345600000000000000000000 : ℚ),
  (100783901445582398513728019 / 1281024000000000000000000000 : ℚ),
  (398327664707830141165615609 / 5188147200000000000000000000 : ℚ),
  (3107163726237156790588940029 / 41505177600000000000000000000 : ℚ),
  (30412486624106192018671 / 417000000000000000000000 : ℚ)]

/-! One kernel check per knot (bounded kernel caches). -/

theorem tar1668_k0 : checkTariffAt (1668 / 1000) tar1668 0 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k1 : checkTariffAt (1668 / 1000) tar1668 1 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k2 : checkTariffAt (1668 / 1000) tar1668 2 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k3 : checkTariffAt (1668 / 1000) tar1668 3 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k4 : checkTariffAt (1668 / 1000) tar1668 4 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k5 : checkTariffAt (1668 / 1000) tar1668 5 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k6 : checkTariffAt (1668 / 1000) tar1668 6 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k7 : checkTariffAt (1668 / 1000) tar1668 7 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k8 : checkTariffAt (1668 / 1000) tar1668 8 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k9 : checkTariffAt (1668 / 1000) tar1668 9 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k10 : checkTariffAt (1668 / 1000) tar1668 10 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k11 : checkTariffAt (1668 / 1000) tar1668 11 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k12 : checkTariffAt (1668 / 1000) tar1668 12 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k13 : checkTariffAt (1668 / 1000) tar1668 13 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k14 : checkTariffAt (1668 / 1000) tar1668 14 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k15 : checkTariffAt (1668 / 1000) tar1668 15 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k16 : checkTariffAt (1668 / 1000) tar1668 16 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k17 : checkTariffAt (1668 / 1000) tar1668 17 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k18 : checkTariffAt (1668 / 1000) tar1668 18 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k19 : checkTariffAt (1668 / 1000) tar1668 19 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k20 : checkTariffAt (1668 / 1000) tar1668 20 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k21 : checkTariffAt (1668 / 1000) tar1668 21 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k22 : checkTariffAt (1668 / 1000) tar1668 22 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k23 : checkTariffAt (1668 / 1000) tar1668 23 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k24 : checkTariffAt (1668 / 1000) tar1668 24 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k25 : checkTariffAt (1668 / 1000) tar1668 25 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k26 : checkTariffAt (1668 / 1000) tar1668 26 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k27 : checkTariffAt (1668 / 1000) tar1668 27 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k28 : checkTariffAt (1668 / 1000) tar1668 28 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k29 : checkTariffAt (1668 / 1000) tar1668 29 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k30 : checkTariffAt (1668 / 1000) tar1668 30 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k31 : checkTariffAt (1668 / 1000) tar1668 31 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k32 : checkTariffAt (1668 / 1000) tar1668 32 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k33 : checkTariffAt (1668 / 1000) tar1668 33 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k34 : checkTariffAt (1668 / 1000) tar1668 34 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k35 : checkTariffAt (1668 / 1000) tar1668 35 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k36 : checkTariffAt (1668 / 1000) tar1668 36 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k37 : checkTariffAt (1668 / 1000) tar1668 37 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k38 : checkTariffAt (1668 / 1000) tar1668 38 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k39 : checkTariffAt (1668 / 1000) tar1668 39 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k40 : checkTariffAt (1668 / 1000) tar1668 40 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k41 : checkTariffAt (1668 / 1000) tar1668 41 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k42 : checkTariffAt (1668 / 1000) tar1668 42 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k43 : checkTariffAt (1668 / 1000) tar1668 43 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k44 : checkTariffAt (1668 / 1000) tar1668 44 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k45 : checkTariffAt (1668 / 1000) tar1668 45 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k46 : checkTariffAt (1668 / 1000) tar1668 46 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k47 : checkTariffAt (1668 / 1000) tar1668 47 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k48 : checkTariffAt (1668 / 1000) tar1668 48 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k49 : checkTariffAt (1668 / 1000) tar1668 49 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k50 : checkTariffAt (1668 / 1000) tar1668 50 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k51 : checkTariffAt (1668 / 1000) tar1668 51 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k52 : checkTariffAt (1668 / 1000) tar1668 52 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k53 : checkTariffAt (1668 / 1000) tar1668 53 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k54 : checkTariffAt (1668 / 1000) tar1668 54 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k55 : checkTariffAt (1668 / 1000) tar1668 55 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k56 : checkTariffAt (1668 / 1000) tar1668 56 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k57 : checkTariffAt (1668 / 1000) tar1668 57 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k58 : checkTariffAt (1668 / 1000) tar1668 58 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k59 : checkTariffAt (1668 / 1000) tar1668 59 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k60 : checkTariffAt (1668 / 1000) tar1668 60 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k61 : checkTariffAt (1668 / 1000) tar1668 61 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k62 : checkTariffAt (1668 / 1000) tar1668 62 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k63 : checkTariffAt (1668 / 1000) tar1668 63 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k64 : checkTariffAt (1668 / 1000) tar1668 64 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k65 : checkTariffAt (1668 / 1000) tar1668 65 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k66 : checkTariffAt (1668 / 1000) tar1668 66 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k67 : checkTariffAt (1668 / 1000) tar1668 67 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k68 : checkTariffAt (1668 / 1000) tar1668 68 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k69 : checkTariffAt (1668 / 1000) tar1668 69 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k70 : checkTariffAt (1668 / 1000) tar1668 70 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k71 : checkTariffAt (1668 / 1000) tar1668 71 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k72 : checkTariffAt (1668 / 1000) tar1668 72 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k73 : checkTariffAt (1668 / 1000) tar1668 73 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k74 : checkTariffAt (1668 / 1000) tar1668 74 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k75 : checkTariffAt (1668 / 1000) tar1668 75 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k76 : checkTariffAt (1668 / 1000) tar1668 76 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k77 : checkTariffAt (1668 / 1000) tar1668 77 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k78 : checkTariffAt (1668 / 1000) tar1668 78 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k79 : checkTariffAt (1668 / 1000) tar1668 79 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k80 : checkTariffAt (1668 / 1000) tar1668 80 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k81 : checkTariffAt (1668 / 1000) tar1668 81 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k82 : checkTariffAt (1668 / 1000) tar1668 82 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k83 : checkTariffAt (1668 / 1000) tar1668 83 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k84 : checkTariffAt (1668 / 1000) tar1668 84 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k85 : checkTariffAt (1668 / 1000) tar1668 85 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k86 : checkTariffAt (1668 / 1000) tar1668 86 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k87 : checkTariffAt (1668 / 1000) tar1668 87 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k88 : checkTariffAt (1668 / 1000) tar1668 88 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k89 : checkTariffAt (1668 / 1000) tar1668 89 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k90 : checkTariffAt (1668 / 1000) tar1668 90 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k91 : checkTariffAt (1668 / 1000) tar1668 91 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k92 : checkTariffAt (1668 / 1000) tar1668 92 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k93 : checkTariffAt (1668 / 1000) tar1668 93 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k94 : checkTariffAt (1668 / 1000) tar1668 94 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k95 : checkTariffAt (1668 / 1000) tar1668 95 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k96 : checkTariffAt (1668 / 1000) tar1668 96 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k97 : checkTariffAt (1668 / 1000) tar1668 97 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k98 : checkTariffAt (1668 / 1000) tar1668 98 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k99 : checkTariffAt (1668 / 1000) tar1668 99 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k100 : checkTariffAt (1668 / 1000) tar1668 100 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k101 : checkTariffAt (1668 / 1000) tar1668 101 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k102 : checkTariffAt (1668 / 1000) tar1668 102 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k103 : checkTariffAt (1668 / 1000) tar1668 103 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k104 : checkTariffAt (1668 / 1000) tar1668 104 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k105 : checkTariffAt (1668 / 1000) tar1668 105 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k106 : checkTariffAt (1668 / 1000) tar1668 106 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k107 : checkTariffAt (1668 / 1000) tar1668 107 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k108 : checkTariffAt (1668 / 1000) tar1668 108 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k109 : checkTariffAt (1668 / 1000) tar1668 109 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k110 : checkTariffAt (1668 / 1000) tar1668 110 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k111 : checkTariffAt (1668 / 1000) tar1668 111 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k112 : checkTariffAt (1668 / 1000) tar1668 112 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k113 : checkTariffAt (1668 / 1000) tar1668 113 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k114 : checkTariffAt (1668 / 1000) tar1668 114 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k115 : checkTariffAt (1668 / 1000) tar1668 115 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k116 : checkTariffAt (1668 / 1000) tar1668 116 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k117 : checkTariffAt (1668 / 1000) tar1668 117 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k118 : checkTariffAt (1668 / 1000) tar1668 118 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k119 : checkTariffAt (1668 / 1000) tar1668 119 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k120 : checkTariffAt (1668 / 1000) tar1668 120 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k121 : checkTariffAt (1668 / 1000) tar1668 121 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k122 : checkTariffAt (1668 / 1000) tar1668 122 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k123 : checkTariffAt (1668 / 1000) tar1668 123 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k124 : checkTariffAt (1668 / 1000) tar1668 124 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k125 : checkTariffAt (1668 / 1000) tar1668 125 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k126 : checkTariffAt (1668 / 1000) tar1668 126 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k127 : checkTariffAt (1668 / 1000) tar1668 127 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k128 : checkTariffAt (1668 / 1000) tar1668 128 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k129 : checkTariffAt (1668 / 1000) tar1668 129 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k130 : checkTariffAt (1668 / 1000) tar1668 130 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k131 : checkTariffAt (1668 / 1000) tar1668 131 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k132 : checkTariffAt (1668 / 1000) tar1668 132 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k133 : checkTariffAt (1668 / 1000) tar1668 133 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k134 : checkTariffAt (1668 / 1000) tar1668 134 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k135 : checkTariffAt (1668 / 1000) tar1668 135 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k136 : checkTariffAt (1668 / 1000) tar1668 136 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k137 : checkTariffAt (1668 / 1000) tar1668 137 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k138 : checkTariffAt (1668 / 1000) tar1668 138 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k139 : checkTariffAt (1668 / 1000) tar1668 139 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k140 : checkTariffAt (1668 / 1000) tar1668 140 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k141 : checkTariffAt (1668 / 1000) tar1668 141 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k142 : checkTariffAt (1668 / 1000) tar1668 142 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k143 : checkTariffAt (1668 / 1000) tar1668 143 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1668_k144 : checkTariffAt (1668 / 1000) tar1668 144 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)

theorem tar1668_ok : checkTariffs (1668 / 1000) tar1668 = true :=
  checkTariffs_of_at (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append tar1668_k0
    tar1668_k1)
    tar1668_k2)
    tar1668_k3)
    tar1668_k4)
    tar1668_k5)
    tar1668_k6)
    tar1668_k7)
    tar1668_k8)
    tar1668_k9)
    tar1668_k10)
    tar1668_k11)
    tar1668_k12)
    tar1668_k13)
    tar1668_k14)
    tar1668_k15)
    tar1668_k16)
    tar1668_k17)
    tar1668_k18)
    tar1668_k19)
    tar1668_k20)
    tar1668_k21)
    tar1668_k22)
    tar1668_k23)
    tar1668_k24)
    tar1668_k25)
    tar1668_k26)
    tar1668_k27)
    tar1668_k28)
    tar1668_k29)
    tar1668_k30)
    tar1668_k31)
    tar1668_k32)
    tar1668_k33)
    tar1668_k34)
    tar1668_k35)
    tar1668_k36)
    tar1668_k37)
    tar1668_k38)
    tar1668_k39)
    tar1668_k40)
    tar1668_k41)
    tar1668_k42)
    tar1668_k43)
    tar1668_k44)
    tar1668_k45)
    tar1668_k46)
    tar1668_k47)
    tar1668_k48)
    tar1668_k49)
    tar1668_k50)
    tar1668_k51)
    tar1668_k52)
    tar1668_k53)
    tar1668_k54)
    tar1668_k55)
    tar1668_k56)
    tar1668_k57)
    tar1668_k58)
    tar1668_k59)
    tar1668_k60)
    tar1668_k61)
    tar1668_k62)
    tar1668_k63)
    tar1668_k64)
    tar1668_k65)
    tar1668_k66)
    tar1668_k67)
    tar1668_k68)
    tar1668_k69)
    tar1668_k70)
    tar1668_k71)
    tar1668_k72)
    tar1668_k73)
    tar1668_k74)
    tar1668_k75)
    tar1668_k76)
    tar1668_k77)
    tar1668_k78)
    tar1668_k79)
    tar1668_k80)
    tar1668_k81)
    tar1668_k82)
    tar1668_k83)
    tar1668_k84)
    tar1668_k85)
    tar1668_k86)
    tar1668_k87)
    tar1668_k88)
    tar1668_k89)
    tar1668_k90)
    tar1668_k91)
    tar1668_k92)
    tar1668_k93)
    tar1668_k94)
    tar1668_k95)
    tar1668_k96)
    tar1668_k97)
    tar1668_k98)
    tar1668_k99)
    tar1668_k100)
    tar1668_k101)
    tar1668_k102)
    tar1668_k103)
    tar1668_k104)
    tar1668_k105)
    tar1668_k106)
    tar1668_k107)
    tar1668_k108)
    tar1668_k109)
    tar1668_k110)
    tar1668_k111)
    tar1668_k112)
    tar1668_k113)
    tar1668_k114)
    tar1668_k115)
    tar1668_k116)
    tar1668_k117)
    tar1668_k118)
    tar1668_k119)
    tar1668_k120)
    tar1668_k121)
    tar1668_k122)
    tar1668_k123)
    tar1668_k124)
    tar1668_k125)
    tar1668_k126)
    tar1668_k127)
    tar1668_k128)
    tar1668_k129)
    tar1668_k130)
    tar1668_k131)
    tar1668_k132)
    tar1668_k133)
    tar1668_k134)
    tar1668_k135)
    tar1668_k136)
    tar1668_k137)
    tar1668_k138)
    tar1668_k139)
    tar1668_k140)
    tar1668_k141)
    tar1668_k142)
    tar1668_k143)
    tar1668_k144)

end Selector

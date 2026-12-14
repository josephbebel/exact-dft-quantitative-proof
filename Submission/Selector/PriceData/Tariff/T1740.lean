-- Tariff table `tar1740`: the values `tariff (κ/144) (1740/1000)` for `κ ≤ 144`. Each knot is a
-- separate `decide +kernel` check through `checkTariffAt_of_fast`; `tar1740_ok` combines them.
import Submission.Selector.PriceFast

namespace Selector

/-- Tariffs at the knots `κ/144`, `κ ≤ 144`, for `γ = 1740/1000`. -/
def tar1740 : List ℚ := [
  (-71583 / 250000000000000000 : ℚ),
  (38127546420467912875003211 / 9621504000000000000000000000 : ℚ),
  (17034799300761204873831713 / 2164838400000000000000000000 : ℚ),
  (7516541223871206432274259 / 641433600000000000000000000 : ℚ),
  (1748922787852654994613157 / 112752000000000000000000000 : ℚ),
  (333342596757496598347181513 / 17318707200000000000000000000 : ℚ),
  (4595732910341337221110067 / 200448000000000000000000000 : ℚ),
  (229910690380651520961426241 / 8659353600000000000000000000 : ℚ),
  (1018737399468708569628497 / 33825600000000000000000000 : ℚ),
  (2995826778090198768759629 / 89088000000000000000000000 : ℚ),
  (6689665934516447374352983 / 180403200000000000000000000 : ℚ),
  (350526148226824699153016111 / 8659353600000000000000000000 : ℚ),
  (43919159684788315681171 / 1002240000000000000000000 : ℚ),
  (81582164904839167098441367 / 1731870720000000000000000000 : ℚ),
  (544843432960678473868958093 / 10824192000000000000000000000 : ℚ),
  (3813614047430284689478139 / 71270400000000000000000000 : ℚ),
  (74821436290244729852719 / 1321312500000000000000000 : ℚ),
  (1033725274183521062388425021 / 17318707200000000000000000000 : ℚ),
  (17454144054196694903009 / 278400000000000000000000 : ℚ),
  (52633701225719588597743921 / 801792000000000000000000000 : ℚ),
  (18547329764138054001251621 / 270604800000000000000000000 : ℚ),
  (228928361277307729580988779 / 3207168000000000000000000000 : ℚ),
  (160555309598576765738880331 / 2164838400000000000000000000 : ℚ),
  (147968842660254642165988693 / 1924300800000000000000000000 : ℚ),
  (498425593783562927172241 / 6264000000000000000000000 : ℚ),
  (284685537247844817033619979 / 3463741440000000000000000000 : ℚ),
  (101935015243922812298108363 / 1202688000000000000000000000 : ℚ),
  (518298905345111242536957 / 5939200000000000000000000 : ℚ),
  (899257454549100071511013 / 10022400000000000000000000 : ℚ),
  (27509296065670567331573663 / 298598400000000000000000000 : ℚ),
  (39453841427569587060073 / 417600000000000000000000 : ℚ),
  (8379959165961146049489140111 / 86593536000000000000000000000 : ℚ),
  (20932970782959429031369 / 211410000000000000000000 : ℚ),
  (64916468097598361935259417 / 641433600000000000000000000 : ℚ),
  (74572602986024772816416779 / 721612800000000000000000000 : ℚ),
  (608608727217494673326809411 / 5772902400000000000000000000 : ℚ),
  (598315193213468605955651 / 5568000000000000000000000 : ℚ),
  (379053311367771678062628779 / 3463741440000000000000000000 : ℚ),
  (2410788887229789263889881 / 21648384000000000000000000 : ℚ),
  (363166168906527925535865271 / 3207168000000000000000000000 : ℚ),
  (1945966138904229766713161 / 16912800000000000000000000 : ℚ),
  (1264594624531914184455224369 / 10824192000000000000000000000 : ℚ),
  (9505314171903274049638583 / 80179200000000000000000000 : ℚ),
  (2082063123191942076128913521 / 17318707200000000000000000000 : ℚ),
  (164851693469125003374917719 / 1353024000000000000000000000 : ℚ),
  (351813677321561763341663 / 2850816000000000000000000 : ℚ),
  (450743126754458209579762313 / 3608064000000000000000000000 : ℚ),
  (1094501576169520818873104597 / 8659353600000000000000000000 : ℚ),
  (4003149078098870866319 / 31320000000000000000000 : ℚ),
  (1864421964986930410612224511 / 14432256000000000000000000000 : ℚ),
  (1412614510595037956365399 / 10824192000000000000000000 : ℚ),
  (140877585935640754397653441 / 1069056000000000000000000000 : ℚ),
  (35990819540216875880785133 / 270604800000000000000000000 : ℚ),
  (51639444963752400834633161 / 384860160000000000000000000 : ℚ),
  (401802092618833167951647 / 2969600000000000000000000 : ℚ),
  (1181011023609433625490530743 / 8659353600000000000000000000 : ℚ),
  (11620688797765670832580319 / 84564000000000000000000000 : ℚ),
  (29592595434920864083254019 / 213811200000000000000000000 : ℚ),
  (192630664619452110865483 / 1382400000000000000000000 : ℚ),
  (12143763768059297943662154631 / 86593536000000000000000000000 : ℚ),
  (52371251786897229955201 / 371200000000000000000000 : ℚ),
  (12286618285762349576421534671 / 86593536000000000000000000000 : ℚ),
  (2470429984918575597632587 / 17318707200000000000000000 : ℚ),
  (204342204388316258079797 / 1425408000000000000000000 : ℚ),
  (84578205498011601974317 / 587250000000000000000000 : ℚ),
  (2505100721803549337344529783 / 17318707200000000000000000000 : ℚ),
  (4851711869669954383582409 / 33408000000000000000000000 : ℚ),
  (157774922163484471835348497 / 1082419200000000000000000000 : ℚ),
  (1978844195679588930299249 / 13530240000000000000000000 : ℚ),
  (235249889062108380464833007 / 1603584000000000000000000000 : ℚ),
  (318467425597195372401690247 / 2164838400000000000000000000 : ℚ),
  (1596280230259121691239310983 / 10824192000000000000000000000 : ℚ),
  (10286585783374107992213 / 69600000000000000000000 : ℚ),
  (2564495491400975341355876851 / 17318707200000000000000000000 : ℚ),
  (1605403613165118483689513023 / 10824192000000000000000000000 : ℚ),
  (9526254403499682969054829 / 64143360000000000000000000 : ℚ),
  (100579310419192788864190603 / 676512000000000000000000000 : ℚ),
  (2576876909969428602600704413 / 17318707200000000000000000000 : ℚ),
  (95490168761692933691609 / 641433600000000000000000 : ℚ),
  (515781897065418380213166727 / 3463741440000000000000000000 : ℚ),
  (629616190061321514194747 / 4228200000000000000000000 : ℚ),
  (707335001457881652039817 / 4751360000000000000000000 : ℚ),
  (17895140525439189062022529 / 120268800000000000000000000 : ℚ),
  (257490664863513714949871887 / 1731870720000000000000000000 : ℚ),
  (620240548131166114729799 / 4176000000000000000000000 : ℚ),
  (2568971387915442644188704827 / 17318707200000000000000000000 : ℚ),
  (100196965411389171082760179 / 676512000000000000000000000 : ℚ),
  (654018057933452932523383 / 4423680000000000000000000 : ℚ),
  (31192539785464380130181 / 211410000000000000000000 : ℚ),
  (4249141889602488295254094733 / 28864512000000000000000000000 : ℚ),
  (261632084228745229118797 / 1781760000000000000000000 : ℚ),
  (12680176887426606037023439403 / 86593536000000000000000000000 : ℚ),
  (7901268867300873111704999 / 54120960000000000000000000 : ℚ),
  (15556680180094229075880623 / 106905600000000000000000000 : ℚ),
  (1569606365332221001324993007 / 10824192000000000000000000000 : ℚ),
  (500395275295948103582698937 / 3463741440000000000000000000 : ℚ),
  (2347222898145082157759 / 16312500000000000000000 : ℚ),
  (2481468759263474548498775531 / 17318707200000000000000000000 : ℚ),
  (154397978155598116130962969 / 1082419200000000000000000000 : ℚ),
  (12647685890799250778550613 / 89088000000000000000000000 : ℚ),
  (3822660251682884711214449 / 27060480000000000000000000 : ℚ),
  (50703151228579641125183341 / 360806400000000000000000000 : ℚ),
  (933820432781044001349083 / 6681600000000000000000000 : ℚ),
  (2406642793683372590907815137 / 17318707200000000000000000000 : ℚ),
  (2336228780700650673064267 / 16912800000000000000000000 : ℚ),
  (88053159387702425872185787 / 641433600000000000000000000 : ℚ),
  (369071904560830355981549567 / 2706048000000000000000000000 : ℚ),
  (97757467427033256608253667 / 721612800000000000000000000 : ℚ),
  (49935671078544485004429 / 371200000000000000000000 : ℚ),
  (1156462406009933634171017533 / 8659353600000000000000000000 : ℚ),
  (71736371908122312479088721 / 541209600000000000000000000 : ℚ),
  (35150033654524525355216443 / 267264000000000000000000000 : ℚ),
  (22064510567581962728531 / 169128000000000000000000 : ℚ),
  (89624848889057617145600599 / 692748288000000000000000000 : ℚ),
  (12855175950354051408460397 / 100224000000000000000000000 : ℚ),
  (2201671616502881059049165789 / 17318707200000000000000000000 : ℚ),
  (65299300535044047179801 / 518400000000000000000000 : ℚ),
  (889268645693775338528701 / 7127040000000000000000000 : ℚ),
  (53497227203046206365569901 / 432967680000000000000000000 : ℚ),
  (10592119971189887980449155209 / 86593536000000000000000000000 : ℚ),
  (151658972441809162799569 / 1252800000000000000000000 : ℚ),
  (2074224100682511403867806779 / 17318707200000000000000000000 : ℚ),
  (85479227644408925311913941 / 721612800000000000000000000 : ℚ),
  (18781220161150413443986669 / 160358400000000000000000000 : ℚ),
  (156628209209091030027642073 / 1353024000000000000000000000 : ℚ),
  (8804068361161779837657107 / 76972032000000000000000000 : ℚ),
  (5032409168187595249598183 / 44544000000000000000000000 : ℚ),
  (1931902965215335074978043973 / 17318707200000000000000000000 : ℚ),
  (3879451864590871677247 / 35235000000000000000000 : ℚ),
  (348404123596802678304937331 / 3207168000000000000000000000 : ℚ),
  (38657732134021258592130481 / 360806400000000000000000000 : ℚ),
  (4573501752467368186439107609 / 43296768000000000000000000000 : ℚ),
  (1043331491514355490661169 / 10022400000000000000000000 : ℚ),
  (888002672111380628458638659 / 8659353600000000000000000000 : ℚ),
  (40481298902469775917797587 / 400896000000000000000000000 : ℚ),
  (590275353663195200796291 / 5939200000000000000000000 : ℚ),
  (3307350755461962685446227 / 33825600000000000000000000 : ℚ),
  (66606393718345838382500819 / 692748288000000000000000000 : ℚ),
  (10102700250951978113267 / 106905600000000000000000 : ℚ),
  (1607802097528202215676775637 / 17318707200000000000000000000 : ℚ),
  (12333277403824294735099363 / 135302400000000000000000000 : ℚ),
  (286891729889760342326941729 / 3207168000000000000000000000 : ℚ),
  (12662293706531908803477731 / 144322560000000000000000000 : ℚ),
  (372361209862896746600798717 / 4329676800000000000000000000 : ℚ),
  (1832473468823109972983 / 21750000000000000000000 : ℚ)]

/-! One kernel check per knot (bounded kernel caches). -/

theorem tar1740_k0 : checkTariffAt (1740 / 1000) tar1740 0 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k1 : checkTariffAt (1740 / 1000) tar1740 1 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k2 : checkTariffAt (1740 / 1000) tar1740 2 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k3 : checkTariffAt (1740 / 1000) tar1740 3 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k4 : checkTariffAt (1740 / 1000) tar1740 4 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k5 : checkTariffAt (1740 / 1000) tar1740 5 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k6 : checkTariffAt (1740 / 1000) tar1740 6 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k7 : checkTariffAt (1740 / 1000) tar1740 7 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k8 : checkTariffAt (1740 / 1000) tar1740 8 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k9 : checkTariffAt (1740 / 1000) tar1740 9 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k10 : checkTariffAt (1740 / 1000) tar1740 10 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k11 : checkTariffAt (1740 / 1000) tar1740 11 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k12 : checkTariffAt (1740 / 1000) tar1740 12 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k13 : checkTariffAt (1740 / 1000) tar1740 13 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k14 : checkTariffAt (1740 / 1000) tar1740 14 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k15 : checkTariffAt (1740 / 1000) tar1740 15 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k16 : checkTariffAt (1740 / 1000) tar1740 16 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k17 : checkTariffAt (1740 / 1000) tar1740 17 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k18 : checkTariffAt (1740 / 1000) tar1740 18 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k19 : checkTariffAt (1740 / 1000) tar1740 19 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k20 : checkTariffAt (1740 / 1000) tar1740 20 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k21 : checkTariffAt (1740 / 1000) tar1740 21 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k22 : checkTariffAt (1740 / 1000) tar1740 22 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k23 : checkTariffAt (1740 / 1000) tar1740 23 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k24 : checkTariffAt (1740 / 1000) tar1740 24 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k25 : checkTariffAt (1740 / 1000) tar1740 25 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k26 : checkTariffAt (1740 / 1000) tar1740 26 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k27 : checkTariffAt (1740 / 1000) tar1740 27 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k28 : checkTariffAt (1740 / 1000) tar1740 28 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k29 : checkTariffAt (1740 / 1000) tar1740 29 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k30 : checkTariffAt (1740 / 1000) tar1740 30 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k31 : checkTariffAt (1740 / 1000) tar1740 31 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k32 : checkTariffAt (1740 / 1000) tar1740 32 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k33 : checkTariffAt (1740 / 1000) tar1740 33 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k34 : checkTariffAt (1740 / 1000) tar1740 34 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k35 : checkTariffAt (1740 / 1000) tar1740 35 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k36 : checkTariffAt (1740 / 1000) tar1740 36 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k37 : checkTariffAt (1740 / 1000) tar1740 37 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k38 : checkTariffAt (1740 / 1000) tar1740 38 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k39 : checkTariffAt (1740 / 1000) tar1740 39 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k40 : checkTariffAt (1740 / 1000) tar1740 40 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k41 : checkTariffAt (1740 / 1000) tar1740 41 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k42 : checkTariffAt (1740 / 1000) tar1740 42 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k43 : checkTariffAt (1740 / 1000) tar1740 43 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k44 : checkTariffAt (1740 / 1000) tar1740 44 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k45 : checkTariffAt (1740 / 1000) tar1740 45 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k46 : checkTariffAt (1740 / 1000) tar1740 46 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k47 : checkTariffAt (1740 / 1000) tar1740 47 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k48 : checkTariffAt (1740 / 1000) tar1740 48 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k49 : checkTariffAt (1740 / 1000) tar1740 49 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k50 : checkTariffAt (1740 / 1000) tar1740 50 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k51 : checkTariffAt (1740 / 1000) tar1740 51 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k52 : checkTariffAt (1740 / 1000) tar1740 52 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k53 : checkTariffAt (1740 / 1000) tar1740 53 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k54 : checkTariffAt (1740 / 1000) tar1740 54 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k55 : checkTariffAt (1740 / 1000) tar1740 55 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k56 : checkTariffAt (1740 / 1000) tar1740 56 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k57 : checkTariffAt (1740 / 1000) tar1740 57 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k58 : checkTariffAt (1740 / 1000) tar1740 58 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k59 : checkTariffAt (1740 / 1000) tar1740 59 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k60 : checkTariffAt (1740 / 1000) tar1740 60 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k61 : checkTariffAt (1740 / 1000) tar1740 61 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k62 : checkTariffAt (1740 / 1000) tar1740 62 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k63 : checkTariffAt (1740 / 1000) tar1740 63 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k64 : checkTariffAt (1740 / 1000) tar1740 64 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k65 : checkTariffAt (1740 / 1000) tar1740 65 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k66 : checkTariffAt (1740 / 1000) tar1740 66 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k67 : checkTariffAt (1740 / 1000) tar1740 67 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k68 : checkTariffAt (1740 / 1000) tar1740 68 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k69 : checkTariffAt (1740 / 1000) tar1740 69 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k70 : checkTariffAt (1740 / 1000) tar1740 70 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k71 : checkTariffAt (1740 / 1000) tar1740 71 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k72 : checkTariffAt (1740 / 1000) tar1740 72 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k73 : checkTariffAt (1740 / 1000) tar1740 73 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k74 : checkTariffAt (1740 / 1000) tar1740 74 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k75 : checkTariffAt (1740 / 1000) tar1740 75 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k76 : checkTariffAt (1740 / 1000) tar1740 76 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k77 : checkTariffAt (1740 / 1000) tar1740 77 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k78 : checkTariffAt (1740 / 1000) tar1740 78 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k79 : checkTariffAt (1740 / 1000) tar1740 79 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k80 : checkTariffAt (1740 / 1000) tar1740 80 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k81 : checkTariffAt (1740 / 1000) tar1740 81 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k82 : checkTariffAt (1740 / 1000) tar1740 82 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k83 : checkTariffAt (1740 / 1000) tar1740 83 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k84 : checkTariffAt (1740 / 1000) tar1740 84 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k85 : checkTariffAt (1740 / 1000) tar1740 85 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k86 : checkTariffAt (1740 / 1000) tar1740 86 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k87 : checkTariffAt (1740 / 1000) tar1740 87 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k88 : checkTariffAt (1740 / 1000) tar1740 88 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k89 : checkTariffAt (1740 / 1000) tar1740 89 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k90 : checkTariffAt (1740 / 1000) tar1740 90 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k91 : checkTariffAt (1740 / 1000) tar1740 91 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k92 : checkTariffAt (1740 / 1000) tar1740 92 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k93 : checkTariffAt (1740 / 1000) tar1740 93 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k94 : checkTariffAt (1740 / 1000) tar1740 94 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k95 : checkTariffAt (1740 / 1000) tar1740 95 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k96 : checkTariffAt (1740 / 1000) tar1740 96 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k97 : checkTariffAt (1740 / 1000) tar1740 97 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k98 : checkTariffAt (1740 / 1000) tar1740 98 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k99 : checkTariffAt (1740 / 1000) tar1740 99 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k100 : checkTariffAt (1740 / 1000) tar1740 100 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k101 : checkTariffAt (1740 / 1000) tar1740 101 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k102 : checkTariffAt (1740 / 1000) tar1740 102 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k103 : checkTariffAt (1740 / 1000) tar1740 103 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k104 : checkTariffAt (1740 / 1000) tar1740 104 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k105 : checkTariffAt (1740 / 1000) tar1740 105 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k106 : checkTariffAt (1740 / 1000) tar1740 106 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k107 : checkTariffAt (1740 / 1000) tar1740 107 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k108 : checkTariffAt (1740 / 1000) tar1740 108 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k109 : checkTariffAt (1740 / 1000) tar1740 109 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k110 : checkTariffAt (1740 / 1000) tar1740 110 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k111 : checkTariffAt (1740 / 1000) tar1740 111 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k112 : checkTariffAt (1740 / 1000) tar1740 112 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k113 : checkTariffAt (1740 / 1000) tar1740 113 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k114 : checkTariffAt (1740 / 1000) tar1740 114 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k115 : checkTariffAt (1740 / 1000) tar1740 115 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k116 : checkTariffAt (1740 / 1000) tar1740 116 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k117 : checkTariffAt (1740 / 1000) tar1740 117 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k118 : checkTariffAt (1740 / 1000) tar1740 118 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k119 : checkTariffAt (1740 / 1000) tar1740 119 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k120 : checkTariffAt (1740 / 1000) tar1740 120 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k121 : checkTariffAt (1740 / 1000) tar1740 121 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k122 : checkTariffAt (1740 / 1000) tar1740 122 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k123 : checkTariffAt (1740 / 1000) tar1740 123 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k124 : checkTariffAt (1740 / 1000) tar1740 124 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k125 : checkTariffAt (1740 / 1000) tar1740 125 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k126 : checkTariffAt (1740 / 1000) tar1740 126 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k127 : checkTariffAt (1740 / 1000) tar1740 127 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k128 : checkTariffAt (1740 / 1000) tar1740 128 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k129 : checkTariffAt (1740 / 1000) tar1740 129 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k130 : checkTariffAt (1740 / 1000) tar1740 130 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k131 : checkTariffAt (1740 / 1000) tar1740 131 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k132 : checkTariffAt (1740 / 1000) tar1740 132 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k133 : checkTariffAt (1740 / 1000) tar1740 133 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k134 : checkTariffAt (1740 / 1000) tar1740 134 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k135 : checkTariffAt (1740 / 1000) tar1740 135 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k136 : checkTariffAt (1740 / 1000) tar1740 136 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k137 : checkTariffAt (1740 / 1000) tar1740 137 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k138 : checkTariffAt (1740 / 1000) tar1740 138 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k139 : checkTariffAt (1740 / 1000) tar1740 139 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k140 : checkTariffAt (1740 / 1000) tar1740 140 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k141 : checkTariffAt (1740 / 1000) tar1740 141 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k142 : checkTariffAt (1740 / 1000) tar1740 142 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k143 : checkTariffAt (1740 / 1000) tar1740 143 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)
theorem tar1740_k144 : checkTariffAt (1740 / 1000) tar1740 144 1 = true :=
  checkTariffAt_of_fast (by decide +kernel)

theorem tar1740_ok : checkTariffs (1740 / 1000) tar1740 = true :=
  checkTariffs_of_at (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append (checkTariffAt_append tar1740_k0
    tar1740_k1)
    tar1740_k2)
    tar1740_k3)
    tar1740_k4)
    tar1740_k5)
    tar1740_k6)
    tar1740_k7)
    tar1740_k8)
    tar1740_k9)
    tar1740_k10)
    tar1740_k11)
    tar1740_k12)
    tar1740_k13)
    tar1740_k14)
    tar1740_k15)
    tar1740_k16)
    tar1740_k17)
    tar1740_k18)
    tar1740_k19)
    tar1740_k20)
    tar1740_k21)
    tar1740_k22)
    tar1740_k23)
    tar1740_k24)
    tar1740_k25)
    tar1740_k26)
    tar1740_k27)
    tar1740_k28)
    tar1740_k29)
    tar1740_k30)
    tar1740_k31)
    tar1740_k32)
    tar1740_k33)
    tar1740_k34)
    tar1740_k35)
    tar1740_k36)
    tar1740_k37)
    tar1740_k38)
    tar1740_k39)
    tar1740_k40)
    tar1740_k41)
    tar1740_k42)
    tar1740_k43)
    tar1740_k44)
    tar1740_k45)
    tar1740_k46)
    tar1740_k47)
    tar1740_k48)
    tar1740_k49)
    tar1740_k50)
    tar1740_k51)
    tar1740_k52)
    tar1740_k53)
    tar1740_k54)
    tar1740_k55)
    tar1740_k56)
    tar1740_k57)
    tar1740_k58)
    tar1740_k59)
    tar1740_k60)
    tar1740_k61)
    tar1740_k62)
    tar1740_k63)
    tar1740_k64)
    tar1740_k65)
    tar1740_k66)
    tar1740_k67)
    tar1740_k68)
    tar1740_k69)
    tar1740_k70)
    tar1740_k71)
    tar1740_k72)
    tar1740_k73)
    tar1740_k74)
    tar1740_k75)
    tar1740_k76)
    tar1740_k77)
    tar1740_k78)
    tar1740_k79)
    tar1740_k80)
    tar1740_k81)
    tar1740_k82)
    tar1740_k83)
    tar1740_k84)
    tar1740_k85)
    tar1740_k86)
    tar1740_k87)
    tar1740_k88)
    tar1740_k89)
    tar1740_k90)
    tar1740_k91)
    tar1740_k92)
    tar1740_k93)
    tar1740_k94)
    tar1740_k95)
    tar1740_k96)
    tar1740_k97)
    tar1740_k98)
    tar1740_k99)
    tar1740_k100)
    tar1740_k101)
    tar1740_k102)
    tar1740_k103)
    tar1740_k104)
    tar1740_k105)
    tar1740_k106)
    tar1740_k107)
    tar1740_k108)
    tar1740_k109)
    tar1740_k110)
    tar1740_k111)
    tar1740_k112)
    tar1740_k113)
    tar1740_k114)
    tar1740_k115)
    tar1740_k116)
    tar1740_k117)
    tar1740_k118)
    tar1740_k119)
    tar1740_k120)
    tar1740_k121)
    tar1740_k122)
    tar1740_k123)
    tar1740_k124)
    tar1740_k125)
    tar1740_k126)
    tar1740_k127)
    tar1740_k128)
    tar1740_k129)
    tar1740_k130)
    tar1740_k131)
    tar1740_k132)
    tar1740_k133)
    tar1740_k134)
    tar1740_k135)
    tar1740_k136)
    tar1740_k137)
    tar1740_k138)
    tar1740_k139)
    tar1740_k140)
    tar1740_k141)
    tar1740_k142)
    tar1740_k143)
    tar1740_k144)

end Selector

import Band
import Jump

/-! Connected intervals with explicit Pratt certificates. -/

namespace Gap287.G24
open G23 G23.RenewRow
set_option maxRecDepth 160000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

theorem step0 : LocalRange.Range (target 0) (target (0+1)) :=
  step (p := 82540373815877) (u := 46) (v := 732596)
    (Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨7,3,[2,3]⟩,⟨5,2,[2,2]⟩,⟨41,6,[2,2,2,5]⟩,⟨83,2,[2,41]⟩,⟨167,5,[2,83]⟩,⟨2339,2,[2,7,167]⟩,⟨11,2,[2,5]⟩,⟨661,2,[2,2,3,5,11]⟩,⟨7933,2,[2,2,3,661]⟩,⟨113,3,[2,2,2,2,7]⟩,⟨6781,2,[2,2,3,5,113]⟩,⟨556043,2,[2,41,6781]⟩,⟨1112087,5,[2,556043]⟩,⟨82540373815877,2,[2,2,2339,7933,1112087]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step1 : LocalRange.Range (target 1) (target (1+1)) :=
  step (p := 82746710468249) (u := 247) (v := 526091)
    (Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨5,2,[2,2]⟩,⟨41,6,[2,2,2,5]⟩,⟨739,3,[2,3,3,41]⟩,⟨17,3,[2,2,2,2]⟩,⟨11,2,[2,5]⟩,⟨23,5,[2,11]⟩,⟨67,2,[2,3,11]⟩,⟨7,3,[2,3]⟩,⟨37,2,[2,2,3,3]⟩,⟨149,2,[2,2,37]⟩,⟨2087,5,[2,7,149]⟩,⟨279659,2,[2,67,2087]⟩,⟨559319,13,[2,279659]⟩,⟨51457349,7,[2,2,23,559319]⟩,⟨13996398929,6,[2,2,2,2,17,51457349]⟩,⟨82746710468249,3,[2,2,2,739,13996398929]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step2 : LocalRange.Range (target 2) (target (2+1)) :=
  step (p := 82953562448447) (u := 1580) (v := 133270)
    (Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨7,3,[2,3]⟩,⟨29,2,[2,2,7]⟩,⟨113,3,[2,2,2,2,7]⟩,⟨5,2,[2,2]⟩,⟨1201,11,[2,2,2,2,3,5,5]⟩,⟨814279,3,[2,3,113,1201]⟩,⟨17,3,[2,2,2,2]⟩,⟨41,6,[2,2,2,5]⟩,⟨878221,2,[2,2,3,3,5,7,17,41]⟩,⟨41476781224223,5,[2,29,814279,878221]⟩,⟨82953562448447,5,[2,41476781224223]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step3 : LocalRange.Range (target 3) (target (3+1)) :=
  step (p := 83160931805447) (u := 4) (v := 1001054)
    (Jump.proves_prime (rs := [⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨3,2,[2]⟩,⟨7,3,[2,3]⟩,⟨421,2,[2,2,3,5,7]⟩,⟨23,5,[2,11]⟩,⟨1013,3,[2,2,11,23]⟩,⟨20261,2,[2,2,5,1013]⟩,⟨577,5,[2,2,2,2,2,2,3,3]⟩,⟨27697,5,[2,2,2,2,3,577]⟩,⟨443153,3,[2,2,2,2,27697]⟩,⟨83160931805447,5,[2,11,421,20261,443153]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step4 : LocalRange.Range (target 4) (target (4+1)) :=
  step (p := 83368819510349) (u := 33) (v := 1511739)
    (Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨5,2,[2,2]⟩,⟨7,3,[2,3]⟩,⟨11,2,[2,5]⟩,⟨2311,3,[2,3,5,7,11]⟩,⟨251,6,[2,5,5,5]⟩,⟨503,5,[2,251]⟩,⟨7043,2,[2,7,503]⟩,⟨113,3,[2,2,2,2,7]⟩,⟨29,2,[2,2,7]⟩,⟨59,2,[2,29]⟩,⟨2833,5,[2,2,2,2,3,59]⟩,⟨640259,2,[2,113,2833]⟩,⟨1280519,7,[2,640259]⟩,⟨83368819510349,2,[2,2,2311,7043,1280519]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step5 : LocalRange.Range (target 5) (target (5+1)) :=
  step (p := 83577226892633) (u := 51) (v := 218949)
    (Jump.proves_prime (rs := [⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨23,5,[2,11]⟩,⟨47,5,[2,23]⟩,⟨89,3,[2,2,2,11]⟩,⟨179,2,[2,89]⟩,⟨359,7,[2,179]⟩,⟨719,11,[2,359]⟩,⟨3,2,[2]⟩,⟨751,3,[2,3,5,5,5]⟩,⟨7,3,[2,3]⟩,⟨37423,6,[2,3,3,3,3,3,7,11]⟩,⟨83577226892633,3,[2,2,2,11,47,719,751,37423]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step6 : LocalRange.Range (target 6) (target (6+1)) :=
  step (p := 83786155508537) (u := 116) (v := 952186)
    (Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨13,2,[2,2,3]⟩,⟨19,2,[2,3,3]⟩,⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨89,3,[2,2,2,11]⟩,⟨601,7,[2,2,2,3,5,5]⟩,⟨6011,2,[2,5,601]⟩,⟨23,5,[2,11]⟩,⟨7,3,[2,3]⟩,⟨41,6,[2,2,2,5]⟩,⟨1723,3,[2,3,7,41]⟩,⟨79259,2,[2,23,1723]⟩,⟨83786155508537,3,[2,2,2,13,19,89,6011,79259]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step7 : LocalRange.Range (target 7) (target (7+1)) :=
  step (p := 83995606022843) (u := 232) (v := 58058)
    (Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨5,2,[2,2]⟩,⟨151,6,[2,3,5,5]⟩,⟨7,3,[2,3]⟩,⟨19,2,[2,3,3]⟩,⟨31,3,[2,3,5]⟩,⟨49477,11,[2,2,3,7,19,31]⟩,⟨17,3,[2,2,2,2]⟩,⟨239,7,[2,7,17]⟩,⟨40153,5,[2,2,2,3,7,239]⟩,⟨2810711,13,[2,5,7,40153]⟩,⟨5621423,5,[2,2810711]⟩,⟨83995606022843,2,[2,151,49477,5621423]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step8 : LocalRange.Range (target 8) (target (8+1)) :=
  step (p := 84205580372027) (u := 877) (v := 325247)
    (Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨433,5,[2,2,2,2,3,3,3]⟩,⟨97,5,[2,2,2,2,2,3]⟩,⟨193,5,[2,2,2,2,2,2,3]⟩,⟨112327,5,[2,3,97,193]⟩,⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨67,2,[2,3,11]⟩,⟨269,2,[2,2,67]⟩,⟨1609,7,[2,2,2,3,67]⟩,⟨865643,2,[2,269,1609]⟩,⟨84205580372027,2,[2,433,112327,865643]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step9 : LocalRange.Range (target 9) (target (9+1)) :=
  step (p := 84416079542513) (u := 75) (v := 1264635)
    (Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨7,3,[2,3]⟩,⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨29,2,[2,2,7]⟩,⟨71,7,[2,5,7]⟩,⟨1902517,5,[2,2,3,7,11,29,71]⟩,⟨13,2,[2,2,3]⟩,⟨79,3,[2,3,13]⟩,⟨10271,7,[2,5,13,79]⟩,⟨2773171,2,[2,3,3,3,5,10271]⟩,⟨84416079542513,3,[2,2,2,2,1902517,2773171]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step10 : LocalRange.Range (target 10) (target (10+1)) :=
  step (p := 84627104868179) (u := 49) (v := 892697)
    (Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨7,3,[2,3]⟩,⟨127,3,[2,3,3,7]⟩,⟨33529,7,[2,2,2,3,11,127]⟩,⟨89,3,[2,2,2,11]⟩,⟨211,2,[2,3,5,7]⟩,⟨25321,19,[2,2,2,3,5,211]⟩,⟨1261998641,3,[2,2,2,2,5,7,89,25321]⟩,⟨84627104868179,2,[2,33529,1261998641]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step11 : LocalRange.Range (target 11) (target (11+1)) :=
  step (p := 84838657701509) (u := 230) (v := 200560)
    (Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨7,3,[2,3]⟩,⟨19,2,[2,3,3]⟩,⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨23,5,[2,11]⟩,⟨47,5,[2,23]⟩,⟨283,3,[2,3,47]⟩,⟨751,3,[2,3,5,5,5]⟩,⟨61,2,[2,2,3,5]⟩,⟨977,3,[2,2,2,2,61]⟩,⟨31562000633,3,[2,2,2,19,283,751,977]⟩,⟨21209664425377,5,[2,2,2,2,2,3,7,31562000633]⟩,⟨84838657701509,2,[2,2,21209664425377]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step12 : LocalRange.Range (target 12) (target (12+1)) :=
  step (p := 85050739493033) (u := 361) (v := 830129)
    (Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨37,2,[2,2,3,3]⟩,⟨149,2,[2,2,37]⟩,⟨7,3,[2,3]⟩,⟨13,2,[2,2,3]⟩,⟨17,3,[2,2,2,2]⟩,⟨443,2,[2,13,17]⟩,⟨6203,2,[2,7,443]⟩,⟨239,7,[2,7,17]⟩,⟨479,13,[2,239]⟩,⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨23,5,[2,11]⟩,⟨29,2,[2,2,7]⟩,⟨12007,13,[2,3,3,23,29]⟩,⟨11502707,2,[2,479,12007]⟩,⟨85050739493033,3,[2,2,2,149,6203,11502707]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step13 : LocalRange.Range (target 13) (target (13+1)) :=
  step (p := 85263351356969) (u := 116) (v := 111418)
    (Jump.proves_prime (rs := [⟨5,2,[2,2]⟩,⟨3,2,[2]⟩,⟨19,2,[2,3,3]⟩,⟨7,3,[2,3]⟩,⟨29,2,[2,2,7]⟩,⟨31,3,[2,3,5]⟩,⟨1366481,3,[2,2,2,2,5,19,29,31]⟩,⟨2732963,2,[2,1366481]⟩,⟨13,2,[2,2,3]⟩,⟨17,3,[2,2,2,2]⟩,⟨43,3,[2,3,7]⟩,⟨173,2,[2,2,43]⟩,⟨3899767,6,[2,3,13,17,17,173]⟩,⟨85263351356969,3,[2,2,2,2732963,3899767]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step14 : LocalRange.Range (target 14) (target (14+1)) :=
  step (p := 85476494685719) (u := 645) (v := 400275)
    (Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨19,2,[2,3,3]⟩,⟨457,13,[2,2,2,3,19]⟩,⟨17,3,[2,2,2,2]⟩,⟨3877,2,[2,2,3,17,19]⟩,⟨5,2,[2,2]⟩,⟨7,3,[2,3]⟩,⟨211,2,[2,3,5,7]⟩,⟨1429,6,[2,2,3,7,17]⟩,⟨12060761,3,[2,2,2,5,211,1429]⟩,⟨42738247342859,2,[2,457,3877,12060761]⟩,⟨85476494685719,7,[2,42738247342859]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step15 : LocalRange.Range (target 15) (target (15+1)) :=
  step (p := 85690171144493) (u := 546) (v := 745224)
    (Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨67,2,[2,3,11]⟩,⟨7,3,[2,3]⟩,⟨1373,2,[2,2,7,7,7]⟩,⟨49429,2,[2,2,3,3,1373]⟩,⟨6468661,7,[2,2,3,3,3,3,3,5,11,11,11]⟩,⟨85690171144493,2,[2,2,67,49429,6468661]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step16 : LocalRange.Range (target 16) (target (16+1)) :=
  step (p := 85904381283023) (u := 104) (v := 657646)
    (Jump.proves_prime (rs := [⟨5,2,[2,2]⟩,⟨3,2,[2]⟩,⟨7,3,[2,3]⟩,⟨211,2,[2,3,5,7]⟩,⟨2111,7,[2,5,211]⟩,⟨41,6,[2,2,2,5]⟩,⟨73,5,[2,2,2,3,3]⟩,⟨439,15,[2,3,73]⟩,⟨35999,13,[2,41,439]⟩,⟨71999,7,[2,35999]⟩,⟨101,2,[2,2,5,5]⟩,⟨29,2,[2,2,7]⟩,⟨233,3,[2,2,2,29]⟩,⟨1399,13,[2,3,233]⟩,⟨282599,7,[2,101,1399]⟩,⟨85904381283023,5,[2,2111,71999,282599]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step17 : LocalRange.Range (target 17) (target (17+1)) :=
  step (p := 86119127241779) (u := 133) (v := 9899)
    (Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨5,2,[2,2]⟩,⟨31,3,[2,3,5]⟩,⟨7,3,[2,3]⟩,⟨127,3,[2,3,3,7]⟩,⟨19,2,[2,3,3]⟩,⟨41,6,[2,2,2,5]⟩,⟨83,2,[2,41]⟩,⟨29,2,[2,2,7]⟩,⟨11,2,[2,5]⟩,⟨23,5,[2,11]⟩,⟨47,5,[2,23]⟩,⟨13,2,[2,2,3]⟩,⟨53,2,[2,2,13]⟩,⟨14947,2,[2,3,47,53]⟩,⟨866927,5,[2,29,14947]⟩,⟨5468575517,2,[2,2,19,83,866927]⟩,⟨1389018181319,13,[2,127,5468575517]⟩,⟨86119127241779,2,[2,31,1389018181319]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step18 : LocalRange.Range (target 18) (target (18+1)) :=
  step (p := 86334409918739) (u := 405) (v := 409395)
    (Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨7,3,[2,3]⟩,⟨29,2,[2,2,7]⟩,⟨1567,3,[2,3,3,3,29]⟩,⟨6269,2,[2,2,1567]⟩,⟨5,2,[2,2]⟩,⟨73,5,[2,2,2,3,3]⟩,⟨31,3,[2,3,5]⟩,⟨311,17,[2,5,31]⟩,⟨337,10,[2,2,2,2,3,7]⟩,⟨6885819901,10,[2,2,3,3,5,5,73,311,337]⟩,⟨86334409918739,2,[2,6269,6885819901]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step19 : LocalRange.Range (target 19) (target (19+1)) :=
  step (p := 86550231499793) (u := 1829) (v := 171151)
    (Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨7,3,[2,3]⟩,⟨37,2,[2,2,3,3]⟩,⟨17,3,[2,2,2,2]⟩,⟨23,5,[2,11]⟩,⟨277,5,[2,2,3,23]⟩,⟨65927,5,[2,7,17,277]⟩,⟨853754651,2,[2,5,5,7,37,65927]⟩,⟨5409389468737,5,[2,2,2,2,2,2,3,3,11,853754651]⟩,⟨86550231499793,3,[2,2,2,2,5409389468737]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step20 : LocalRange.Range (target 20) (target (20+1)) :=
  step (p := 86766591162089) (u := 259) (v := 348947)
    (Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨7,3,[2,3]⟩,⟨449,3,[2,2,2,2,2,2,7]⟩,⟨5,2,[2,2]⟩,⟨61,2,[2,2,3,5]⟩,⟨13177,5,[2,2,2,3,3,3,61]⟩,⟨13,2,[2,2,3]⟩,⟨11,2,[2,5]⟩,⟨89,3,[2,2,2,11]⟩,⟨3917,2,[2,2,11,89]⟩,⟨1833157,2,[2,2,3,3,13,3917]⟩,⟨86766591162089,3,[2,2,2,449,13177,1833157]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step21 : LocalRange.Range (target 21) (target (21+1)) :=
  step (p := 86983492346873) (u := 37) (v := 149813)
    (Jump.proves_prime (rs := [⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨3,2,[2]⟩,⟨41,6,[2,2,2,5]⟩,⟨13,2,[2,2,3]⟩,⟨131,2,[2,5,13]⟩,⟨263,5,[2,131]⟩,⟨1579,3,[2,3,263]⟩,⟨7,3,[2,3]⟩,⟨17,3,[2,2,2,2]⟩,⟨424117,2,[2,2,3,3,3,3,7,11,17]⟩,⟨988448776669,2,[2,2,3,3,41,1579,424117]⟩,⟨86983492346873,3,[2,2,2,11,988448776669]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem step22 : LocalRange.Range (target 22) (target (22+1)) :=
  step (p := 87200936056343) (u := 127) (v := 1477403)
    (Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨7,3,[2,3]⟩,⟨13,2,[2,2,3]⟩,⟨53,2,[2,2,13]⟩,⟨743,5,[2,7,53]⟩,⟨5,2,[2,2]⟩,⟨11,2,[2,5]⟩,⟨23,5,[2,11]⟩,⟨139,2,[2,3,23]⟩,⟨257,3,[2,2,2,2,2,2,2,2]⟩,⟨300691,21,[2,3,3,5,13,257]⟩,⟨58681652797,2,[2,2,3,3,3,13,139,300691]⟩,⟨87200936056343,5,[2,743,58681652797]⟩]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem series : LocalRange.Range (target 0) (target 23) :=
  (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join (LocalRange.Range.join step0 step1 (Nat.le_succ _)) step2 (Nat.le_succ _)) step3 (Nat.le_succ _)) step4 (Nat.le_succ _)) step5 (Nat.le_succ _)) step6 (Nat.le_succ _)) step7 (Nat.le_succ _)) step8 (Nat.le_succ _)) step9 (Nat.le_succ _)) step10 (Nat.le_succ _)) step11 (Nat.le_succ _)) step12 (Nat.le_succ _)) step13 (Nat.le_succ _)) step14 (Nat.le_succ _)) step15 (Nat.le_succ _)) step16 (Nat.le_succ _)) step17 (Nat.le_succ _)) step18 (Nat.le_succ _)) step19 (Nat.le_succ _)) step20 (Nat.le_succ _)) step21 (Nat.le_succ _)) step22 (Nat.le_succ _))

#print axioms step0
#print axioms step1
#print axioms step2
#print axioms step3
#print axioms step4
#print axioms step5
#print axioms step6
#print axioms step7
#print axioms step8
#print axioms step9
#print axioms step10
#print axioms step11
#print axioms step12
#print axioms step13
#print axioms step14
#print axioms step15
#print axioms step16
#print axioms step17
#print axioms step18
#print axioms step19
#print axioms step20
#print axioms step21
#print axioms step22
#print axioms series
end Gap287.G24

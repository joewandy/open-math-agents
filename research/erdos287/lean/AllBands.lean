import Dyad2202
import Dyad2266
import Dyad2330
import Dyad2394
import Dyad2458
import Dyad2522
import Dyad2586
import Dyad2650
import Dyad2714
import Dyad2778
import Dyad2842
import Dyad2906
import Dyad2970
import Dyad3034
import Dyad3098
import Dyad3162
import Dyad3226
import Dyad3290
import Dyad3354
import Dyad3418
import Dyad3482
import Dyad3546
import Dyad3610
import Dyad3674
import Dyad3738
import Dyad3802
import Dyad3866
import Dyad3930
import Dyad3994
import Dyad4058
import Dyad4122
import Dyad4186
import Dyad4250
import Dyad4314
import Dyad4378
import Dyad4442
import Dyad4506
import Dyad4570
import Dyad4634
import Dyad4698
import Dyad4762
import Dyad4826
import Dyad4890
import Dyad4954
import Dyad5018
import Dyad5082
import Dyad5146
import Dyad5210
import Dyad5274
import Dyad5338
import Dyad5402
import Dyad5466
import Dyad5530
import Dyad5594
import Dyad5658
import Dyad5722
import Dyad5786
import Dyad5850
import Dyad5914
import Dyad5978
import Dyad6042
import Dyad6106
import Dyad6170
import Dyad6234
import Dyad6298
import Dyad6362
import Dyad6426
import Dyad6490
import Dyad6554
import Dyad6618
import Dyad6682
import Dyad6746
import Dyad6810
import Dyad6874
import Dyad6938
import Dyad7002
import Dyad7066
import Dyad7130
import Dyad7194
import Dyad7258
import Dyad7322
import Dyad7386
import Dyad7450
import Dyad7514
import Dyad7578
import Dyad7642
import Dyad7706
import Dyad7770
import Dyad7834
import Dyad7898
import Dyad7962
import Dyad8026
import Dyad8090
import Dyad8154
import Dyad8218
import Dyad8282
import Dyad8346
import Dyad8410
import Dyad8474
import Dyad8538
import Dyad8602
import Dyad8666
import Dyad8730
import Dyad8794
import Dyad8858
import Dyad8922
import Dyad8986
import Dyad9050
import Dyad9114
import Dyad9178
import Dyad9242
import Dyad9306
import Dyad9370
import Dyad9434
import Dyad9498
import Dyad9562
import Dyad9626
import Dyad9690
import Dyad9754
import Dyad9818
import Dyad9882
import Dyad9946
import Dyad10010
import Dyad10074
import Dyad10138
import Dyad10202
import Dyad10266
import Dyad10330
import Dyad10394
import Dyad10458
import Dyad10522
import Dyad10586
import Dyad10650
import Dyad10714
import Dyad10778
import Dyad10842
import Dyad10906
import Dyad10970
import Dyad11034
import Dyad11098
import Dyad11162
import Dyad11226
import Dyad11290
import Dyad11354
import Dyad11418
import Dyad11482
import Dyad11546
import Dyad11610
import Dyad11674
import Dyad11738
import Dyad11802
import Dyad11866
import Dyad11930
import Dyad11994
import Dyad12058
import Dyad12122
import Dyad12186
import Dyad12250
import Dyad12314
import Dyad12378
import Dyad12442
import Dyad12506
import Dyad12570
import Dyad12634
import Dyad12698
import Dyad12762
import Dyad12826
import Dyad12890
import Dyad12954
import Dyad13018
import Dyad13082
import Dyad13146
import Dyad13210
import Dyad13274
import Dyad13338
import Dyad13402
import Dyad13466

/-! Join consecutive bands of maxima. -/

namespace Gap287.G23.FiniteAll
open FiniteBand
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option exponentiation.threshold 30000

theorem all_rows : Band 2202 13475 :=
  (FiniteBand.join (FiniteBand.join (FiniteBand.join (FiniteBand.join (FiniteBand.join (FiniteBand.join (FiniteBand.join band2202
      band2266)
      (FiniteBand.join band2330
      (FiniteBand.join band2394
      band2458)))
      (FiniteBand.join (FiniteBand.join band2522
      (FiniteBand.join band2586
      band2650))
      (FiniteBand.join band2714
      (FiniteBand.join band2778
      band2842))))
      (FiniteBand.join (FiniteBand.join (FiniteBand.join band2906
      band2970)
      (FiniteBand.join band3034
      (FiniteBand.join band3098
      band3162)))
      (FiniteBand.join (FiniteBand.join band3226
      (FiniteBand.join band3290
      band3354))
      (FiniteBand.join band3418
      (FiniteBand.join band3482
      band3546)))))
      (FiniteBand.join (FiniteBand.join (FiniteBand.join (FiniteBand.join band3610
      band3674)
      (FiniteBand.join band3738
      (FiniteBand.join band3802
      band3866)))
      (FiniteBand.join (FiniteBand.join band3930
      (FiniteBand.join band3994
      band4058))
      (FiniteBand.join band4122
      (FiniteBand.join band4186
      band4250))))
      (FiniteBand.join (FiniteBand.join (FiniteBand.join band4314
      band4378)
      (FiniteBand.join band4442
      (FiniteBand.join band4506
      band4570)))
      (FiniteBand.join (FiniteBand.join band4634
      (FiniteBand.join band4698
      band4762))
      (FiniteBand.join band4826
      (FiniteBand.join band4890
      band4954))))))
      (FiniteBand.join (FiniteBand.join (FiniteBand.join (FiniteBand.join (FiniteBand.join band5018
      band5082)
      (FiniteBand.join band5146
      (FiniteBand.join band5210
      band5274)))
      (FiniteBand.join (FiniteBand.join band5338
      (FiniteBand.join band5402
      band5466))
      (FiniteBand.join band5530
      (FiniteBand.join band5594
      band5658))))
      (FiniteBand.join (FiniteBand.join (FiniteBand.join band5722
      band5786)
      (FiniteBand.join band5850
      (FiniteBand.join band5914
      band5978)))
      (FiniteBand.join (FiniteBand.join band6042
      (FiniteBand.join band6106
      band6170))
      (FiniteBand.join band6234
      (FiniteBand.join band6298
      band6362)))))
      (FiniteBand.join (FiniteBand.join (FiniteBand.join (FiniteBand.join band6426
      band6490)
      (FiniteBand.join band6554
      (FiniteBand.join band6618
      band6682)))
      (FiniteBand.join (FiniteBand.join band6746
      (FiniteBand.join band6810
      band6874))
      (FiniteBand.join band6938
      (FiniteBand.join band7002
      band7066))))
      (FiniteBand.join (FiniteBand.join (FiniteBand.join band7130
      band7194)
      (FiniteBand.join band7258
      (FiniteBand.join band7322
      band7386)))
      (FiniteBand.join (FiniteBand.join band7450
      (FiniteBand.join band7514
      band7578))
      (FiniteBand.join band7642
      (FiniteBand.join band7706
      band7770)))))))
      (FiniteBand.join (FiniteBand.join (FiniteBand.join (FiniteBand.join (FiniteBand.join (FiniteBand.join band7834
      band7898)
      (FiniteBand.join band7962
      (FiniteBand.join band8026
      band8090)))
      (FiniteBand.join (FiniteBand.join band8154
      (FiniteBand.join band8218
      band8282))
      (FiniteBand.join band8346
      (FiniteBand.join band8410
      band8474))))
      (FiniteBand.join (FiniteBand.join (FiniteBand.join band8538
      band8602)
      (FiniteBand.join band8666
      (FiniteBand.join band8730
      band8794)))
      (FiniteBand.join (FiniteBand.join band8858
      (FiniteBand.join band8922
      band8986))
      (FiniteBand.join band9050
      (FiniteBand.join band9114
      band9178)))))
      (FiniteBand.join (FiniteBand.join (FiniteBand.join (FiniteBand.join band9242
      band9306)
      (FiniteBand.join band9370
      (FiniteBand.join band9434
      band9498)))
      (FiniteBand.join (FiniteBand.join band9562
      (FiniteBand.join band9626
      band9690))
      (FiniteBand.join band9754
      (FiniteBand.join band9818
      band9882))))
      (FiniteBand.join (FiniteBand.join (FiniteBand.join band9946
      band10010)
      (FiniteBand.join band10074
      (FiniteBand.join band10138
      band10202)))
      (FiniteBand.join (FiniteBand.join band10266
      (FiniteBand.join band10330
      band10394))
      (FiniteBand.join band10458
      (FiniteBand.join band10522
      band10586))))))
      (FiniteBand.join (FiniteBand.join (FiniteBand.join (FiniteBand.join (FiniteBand.join band10650
      band10714)
      (FiniteBand.join band10778
      (FiniteBand.join band10842
      band10906)))
      (FiniteBand.join (FiniteBand.join band10970
      (FiniteBand.join band11034
      band11098))
      (FiniteBand.join band11162
      (FiniteBand.join band11226
      band11290))))
      (FiniteBand.join (FiniteBand.join (FiniteBand.join band11354
      band11418)
      (FiniteBand.join band11482
      (FiniteBand.join band11546
      band11610)))
      (FiniteBand.join (FiniteBand.join band11674
      (FiniteBand.join band11738
      band11802))
      (FiniteBand.join band11866
      (FiniteBand.join band11930
      band11994)))))
      (FiniteBand.join (FiniteBand.join (FiniteBand.join (FiniteBand.join band12058
      band12122)
      (FiniteBand.join band12186
      (FiniteBand.join band12250
      band12314)))
      (FiniteBand.join (FiniteBand.join band12378
      (FiniteBand.join band12442
      band12506))
      (FiniteBand.join band12570
      (FiniteBand.join band12634
      band12698))))
      (FiniteBand.join (FiniteBand.join (FiniteBand.join band12762
      (FiniteBand.join band12826
      band12890))
      (FiniteBand.join band12954
      (FiniteBand.join band13018
      band13082)))
      (FiniteBand.join (FiniteBand.join band13146
      (FiniteBand.join band13210
      band13274))
      (FiniteBand.join band13338
      (FiniteBand.join band13402
      band13466))))))))
#print axioms all_rows
end Gap287.G23.FiniteAll

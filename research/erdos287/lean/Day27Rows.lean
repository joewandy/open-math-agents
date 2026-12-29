import Day27H13475
import Day27H13539
import Day27H13603
import Day27H13667
import Day27H13731
import Day27H13795
import Day27H13859
import Day27H13923
import Day27H13987
import Day27H14051
import Day27H14115
import Day27H14179
import Day27H14243
import Day27H14307
import Day27H14371
import Day27H14435
import Day27H14499
import Day27H14563
import Day27H14627
import Day27H14691
import Day27H14755
import Day27H14819
import Day27H14883
import Day27H14947
import Day27H15011
import Day27H15075
import Day27H15139
import Day27H15203
import Day27H15267
import Day27H15331
import Day27H15395
import Day27H15459
import Day27H15523
import Day27H15587
import Day27H15651
import Day27H15715
import Day27H15779
import Day27H15843
import Day27H15907
import Day27H15971
import Day27H16035
import Day27H16099
import Day27H16163
import Day27H16227
import Day27H16291
import Day27H16355
import Day27H16419
import Day27H16483
import Day27H16547
import Day27H16611
import Day27H16675
import Day27H16739
import Day27H16803
import Day27H16867
import Day27H16931

/-! Join consecutive bands of maxima. -/

namespace Gap287.G23.SLDay27
open FiniteBand
set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option exponentiation.threshold 40000

theorem all_rows : Band 13475 16970 :=
  (FiniteBand.join (FiniteBand.join (FiniteBand.join (FiniteBand.join (FiniteBand.join band13475
      (FiniteBand.join band13539
      band13603))
      (FiniteBand.join band13667
      (FiniteBand.join band13731
      band13795)))
      (FiniteBand.join (FiniteBand.join band13859
      (FiniteBand.join band13923
      band13987))
      (FiniteBand.join (FiniteBand.join band14051
      band14115)
      (FiniteBand.join band14179
      band14243))))
      (FiniteBand.join (FiniteBand.join (FiniteBand.join band14307
      (FiniteBand.join band14371
      band14435))
      (FiniteBand.join (FiniteBand.join band14499
      band14563)
      (FiniteBand.join band14627
      band14691)))
      (FiniteBand.join (FiniteBand.join band14755
      (FiniteBand.join band14819
      band14883))
      (FiniteBand.join (FiniteBand.join band14947
      band15011)
      (FiniteBand.join band15075
      band15139)))))
      (FiniteBand.join (FiniteBand.join (FiniteBand.join (FiniteBand.join band15203
      (FiniteBand.join band15267
      band15331))
      (FiniteBand.join (FiniteBand.join band15395
      band15459)
      (FiniteBand.join band15523
      band15587)))
      (FiniteBand.join (FiniteBand.join band15651
      (FiniteBand.join band15715
      band15779))
      (FiniteBand.join (FiniteBand.join band15843
      band15907)
      (FiniteBand.join band15971
      band16035))))
      (FiniteBand.join (FiniteBand.join (FiniteBand.join band16099
      (FiniteBand.join band16163
      band16227))
      (FiniteBand.join (FiniteBand.join band16291
      band16355)
      (FiniteBand.join band16419
      band16483)))
      (FiniteBand.join (FiniteBand.join band16547
      (FiniteBand.join band16611
      band16675))
      (FiniteBand.join (FiniteBand.join band16739
      band16803)
      (FiniteBand.join band16867
      band16931))))))
#print axioms all_rows
end Gap287.G23.SLDay27

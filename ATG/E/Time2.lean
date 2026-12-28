module

public import ATG.E.StageWeight

/-! Successive word weights and line centers for a fixed horizon. -/

@[expose] public section

namespace ATG.Projective
open Matrix

def time2w0 (w : Quad) : ℕ :=
  let k := min (typeCode w ![1,1,5,25,125,625]) (typeCode w ![1,1,25,5,625,125])
  if k = 4 then 4 else -- cccc
  if k = 8 then 6 else -- ccca
  if k = 128 then 4 else -- cccu
  if k = 12 then 6 else -- ccaa
  if k = 32 then 10 else -- ccab
  if k = 132 then 4 else -- ccau
  if k = 152 then 6 else -- ccav
  if k = 252 then 0 else -- ccuu
  if k = 752 then 4 else -- ccuv
  if k = 16 then 6 else -- caaa
  if k = 36 then 10 else -- caab
  if k = 136 then 4 else -- caau
  if k = 176 then 10 else -- caav
  if k = 156 then 6 else -- cabu
  if k = 256 then 1 else -- cauu
  if k = 756 then 6 else -- cauv
  if k = 276 then 0 else -- cavv
  if k = 376 then 0 else -- cuuu
  if k = 876 then 2 else -- cuuv
  if k = 20 then 6 else -- aaaa
  if k = 40 then 10 else -- aaab
  if k = 140 then 4 else -- aaau
  if k = 200 then 10 else -- aaav
  if k = 60 then 14 else -- aabb
  if k = 160 then 6 else -- aabu
  if k = 180 then 10 else -- aabv
  if k = 260 then 0 else -- aauu
  if k = 760 then 10 else -- aauv
  if k = 300 then 0 else -- aavv
  if k = 280 then 6 else -- abuu
  if k = 780 then 4 else -- abuv
  if k = 380 then 0 else -- auuu
  if k = 880 then 4 else -- auuv
  if k = 900 then 0 else -- auvv
  if k = 400 then 0 else -- avvv
  if k = 500 then 0 else -- uuuu
  if k = 1000 then 0 else -- uuuv
  if k = 1500 then 0 else -- uuvv
  0

def time2w1 (w : Quad) : ℕ :=
  let k := min (typeCode w ![1,1,5,25,125,625]) (typeCode w ![1,1,25,5,625,125])
  if k = 4 then 4 else -- cccc
  if k = 8 then 6 else -- ccca
  if k = 128 then 4 else -- cccu
  if k = 12 then 6 else -- ccaa
  if k = 32 then 10 else -- ccab
  if k = 132 then 4 else -- ccau
  if k = 152 then 4 else -- ccav
  if k = 252 then 0 else -- ccuu
  if k = 752 then 4 else -- ccuv
  if k = 16 then 6 else -- caaa
  if k = 36 then 10 else -- caab
  if k = 136 then 4 else -- caau
  if k = 176 then 6 else -- caav
  if k = 156 then 5 else -- cabu
  if k = 256 then 0 else -- cauu
  if k = 756 then 4 else -- cauv
  if k = 276 then 0 else -- cavv
  if k = 376 then 0 else -- cuuu
  if k = 876 then 0 else -- cuuv
  if k = 20 then 6 else -- aaaa
  if k = 40 then 10 else -- aaab
  if k = 140 then 4 else -- aaau
  if k = 200 then 6 else -- aaav
  if k = 60 then 14 else -- aabb
  if k = 160 then 4 else -- aabu
  if k = 180 then 10 else -- aabv
  if k = 260 then 0 else -- aauu
  if k = 760 then 4 else -- aauv
  if k = 300 then 0 else -- aavv
  if k = 280 then 0 else -- abuu
  if k = 780 then 0 else -- abuv
  if k = 380 then 0 else -- auuu
  if k = 880 then 0 else -- auuv
  if k = 900 then 0 else -- auvv
  if k = 400 then 0 else -- avvv
  if k = 500 then 0 else -- uuuu
  if k = 1000 then 0 else -- uuuv
  if k = 1500 then 0 else -- uuvv
  0

def time2w2 (w : Quad) : ℕ :=
  let k := min (typeCode w ![1,1,5,25,125,625]) (typeCode w ![1,1,25,5,625,125])
  if k = 4 then 4 else -- cccc
  if k = 8 then 6 else -- ccca
  if k = 128 then 0 else -- cccu
  if k = 12 then 6 else -- ccaa
  if k = 32 then 8 else -- ccab
  if k = 132 then 4 else -- ccau
  if k = 152 then 4 else -- ccav
  if k = 252 then 0 else -- ccuu
  if k = 752 then 0 else -- ccuv
  if k = 16 then 6 else -- caaa
  if k = 36 then 10 else -- caab
  if k = 136 then 4 else -- caau
  if k = 176 then 4 else -- caav
  if k = 156 then 0 else -- cabu
  if k = 256 then 0 else -- cauu
  if k = 756 then 0 else -- cauv
  if k = 276 then 0 else -- cavv
  if k = 376 then 0 else -- cuuu
  if k = 876 then 0 else -- cuuv
  if k = 20 then 6 else -- aaaa
  if k = 40 then 10 else -- aaab
  if k = 140 then 0 else -- aaau
  if k = 200 then 0 else -- aaav
  if k = 60 then 14 else -- aabb
  if k = 160 then 0 else -- aabu
  if k = 180 then 0 else -- aabv
  if k = 260 then 0 else -- aauu
  if k = 760 then 0 else -- aauv
  if k = 300 then 0 else -- aavv
  if k = 280 then 0 else -- abuu
  if k = 780 then 0 else -- abuv
  if k = 380 then 0 else -- auuu
  if k = 880 then 0 else -- auuv
  if k = 900 then 0 else -- auvv
  if k = 400 then 0 else -- avvv
  if k = 500 then 0 else -- uuuu
  if k = 1000 then 0 else -- uuuv
  if k = 1500 then 0 else -- uuvv
  0

def time2c0 (_ : Fin 4) (t : Triple) : ℕ :=
  let w : Quad := (0,t)
  let k := min (typeCode w ![1,1,5,25,125,625]) (typeCode w ![1,1,25,5,625,125])
  if k = 4 then 4 else -- cccc
  if k = 8 then 6 else -- ccca
  if k = 128 then 4 else -- cccu
  if k = 12 then 6 else -- ccaa
  if k = 32 then 10 else -- ccab
  if k = 132 then 4 else -- ccau
  if k = 152 then 6 else -- ccav
  if k = 252 then 0 else -- ccuu
  if k = 752 then 4 else -- ccuv
  if k = 16 then 6 else -- caaa
  if k = 36 then 10 else -- caab
  if k = 136 then 4 else -- caau
  if k = 176 then 10 else -- caav
  if k = 156 then 6 else -- cabu
  if k = 256 then 0 else -- cauu
  if k = 756 then 4 else -- cauv
  if k = 276 then 0 else -- cavv
  if k = 376 then 0 else -- cuuu
  if k = 876 then 0 else -- cuuv
  0

set_option maxHeartbeats 16000000 in
theorem time2bridge0 : Bridge time2w0 time2w1 time2c0 := by decide +kernel

def time2c1 (_ : Fin 4) (t : Triple) : ℕ :=
  let w : Quad := (0,t)
  let k := min (typeCode w ![1,1,5,25,125,625]) (typeCode w ![1,1,25,5,625,125])
  if k = 4 then 4 else -- cccc
  if k = 8 then 6 else -- ccca
  if k = 128 then 4 else -- cccu
  if k = 12 then 6 else -- ccaa
  if k = 32 then 10 else -- ccab
  if k = 132 then 4 else -- ccau
  if k = 152 then 4 else -- ccav
  if k = 252 then 0 else -- ccuu
  if k = 752 then 0 else -- ccuv
  if k = 16 then 6 else -- caaa
  if k = 36 then 10 else -- caab
  if k = 136 then 4 else -- caau
  if k = 176 then 4 else -- caav
  if k = 156 then 0 else -- cabu
  if k = 256 then 0 else -- cauu
  if k = 756 then 0 else -- cauv
  if k = 276 then 0 else -- cavv
  if k = 376 then 0 else -- cuuu
  if k = 876 then 0 else -- cuuv
  0

set_option maxHeartbeats 16000000 in
theorem time2bridge1 : Bridge time2w1 time2w2 time2c1 := by decide +kernel

set_option maxHeartbeats 16000000 in
theorem time2totals :
    volume4 (fun w => time2w0 w * launch 1 w) = 1820 ∧
    volume4 (fun w => time2w2 w * goal4 1 w) = 1872 := by decide +kernel

theorem time2path : WeightPath 2 time2w0 time2w2 :=
  .step time2bridge0 <|
  .step time2bridge1 <|
  .stop _

end ATG.Projective

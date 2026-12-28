module

public import ATG.E.StageWeight

/-! Successive word weights and line centers for a fixed horizon. -/

@[expose] public section

namespace ATG.Projective
open Matrix

def time4w0 (w : Quad) : ℕ :=
  let k := min (typeCode w ![1,1,5,25,125,625]) (typeCode w ![1,1,25,5,625,125])
  if k = 4 then 10 else -- cccc
  if k = 8 then 13 else -- ccca
  if k = 128 then 8 else -- cccu
  if k = 12 then 13 else -- ccaa
  if k = 32 then 20 else -- ccab
  if k = 132 then 8 else -- ccau
  if k = 152 then 12 else -- ccav
  if k = 252 then 4 else -- ccuu
  if k = 752 then 8 else -- ccuv
  if k = 16 then 13 else -- caaa
  if k = 36 then 21 else -- caab
  if k = 136 then 8 else -- caau
  if k = 176 then 13 else -- caav
  if k = 156 then 11 else -- cabu
  if k = 256 then 3 else -- cauu
  if k = 756 then 8 else -- cauv
  if k = 276 then 8 else -- cavv
  if k = 376 then 3 else -- cuuu
  if k = 876 then 4 else -- cuuv
  if k = 20 then 13 else -- aaaa
  if k = 40 then 21 else -- aaab
  if k = 140 then 8 else -- aaau
  if k = 200 then 13 else -- aaav
  if k = 60 then 28 else -- aabb
  if k = 160 then 11 else -- aabu
  if k = 180 then 17 else -- aabv
  if k = 260 then 3 else -- aauu
  if k = 760 then 8 else -- aauv
  if k = 300 then 9 else -- aavv
  if k = 280 then 6 else -- abuu
  if k = 780 then 11 else -- abuv
  if k = 380 then 3 else -- auuu
  if k = 880 then 4 else -- auuv
  if k = 900 then 8 else -- auvv
  if k = 400 then 3 else -- avvv
  if k = 500 then 0 else -- uuuu
  if k = 1000 then 4 else -- uuuv
  if k = 1500 then 4 else -- uuvv
  0

def time4w1 (w : Quad) : ℕ :=
  let k := min (typeCode w ![1,1,5,25,125,625]) (typeCode w ![1,1,25,5,625,125])
  if k = 4 then 10 else -- cccc
  if k = 8 then 13 else -- ccca
  if k = 128 then 8 else -- cccu
  if k = 12 then 13 else -- ccaa
  if k = 32 then 20 else -- ccab
  if k = 132 then 8 else -- ccau
  if k = 152 then 12 else -- ccav
  if k = 252 then 4 else -- ccuu
  if k = 752 then 8 else -- ccuv
  if k = 16 then 13 else -- caaa
  if k = 36 then 21 else -- caab
  if k = 136 then 8 else -- caau
  if k = 176 then 13 else -- caav
  if k = 156 then 11 else -- cabu
  if k = 256 then 3 else -- cauu
  if k = 756 then 8 else -- cauv
  if k = 276 then 6 else -- cavv
  if k = 376 then 3 else -- cuuu
  if k = 876 then 4 else -- cuuv
  if k = 20 then 13 else -- aaaa
  if k = 40 then 21 else -- aaab
  if k = 140 then 8 else -- aaau
  if k = 200 then 13 else -- aaav
  if k = 60 then 28 else -- aabb
  if k = 160 then 11 else -- aabu
  if k = 180 then 17 else -- aabv
  if k = 260 then 3 else -- aauu
  if k = 760 then 8 else -- aauv
  if k = 300 then 9 else -- aavv
  if k = 280 then 6 else -- abuu
  if k = 780 then 11 else -- abuv
  if k = 380 then 3 else -- auuu
  if k = 880 then 3 else -- auuv
  if k = 900 then 8 else -- auvv
  if k = 400 then 3 else -- avvv
  if k = 500 then 0 else -- uuuu
  if k = 1000 then 1 else -- uuuv
  if k = 1500 then 4 else -- uuvv
  0

def time4w2 (w : Quad) : ℕ :=
  let k := min (typeCode w ![1,1,5,25,125,625]) (typeCode w ![1,1,25,5,625,125])
  if k = 4 then 10 else -- cccc
  if k = 8 then 13 else -- ccca
  if k = 128 then 8 else -- cccu
  if k = 12 then 13 else -- ccaa
  if k = 32 then 20 else -- ccab
  if k = 132 then 8 else -- ccau
  if k = 152 then 12 else -- ccav
  if k = 252 then 4 else -- ccuu
  if k = 752 then 8 else -- ccuv
  if k = 16 then 13 else -- caaa
  if k = 36 then 21 else -- caab
  if k = 136 then 8 else -- caau
  if k = 176 then 13 else -- caav
  if k = 156 then 11 else -- cabu
  if k = 256 then 3 else -- cauu
  if k = 756 then 8 else -- cauv
  if k = 276 then 6 else -- cavv
  if k = 376 then 0 else -- cuuu
  if k = 876 then 4 else -- cuuv
  if k = 20 then 13 else -- aaaa
  if k = 40 then 21 else -- aaab
  if k = 140 then 8 else -- aaau
  if k = 200 then 13 else -- aaav
  if k = 60 then 28 else -- aabb
  if k = 160 then 11 else -- aabu
  if k = 180 then 17 else -- aabv
  if k = 260 then 3 else -- aauu
  if k = 760 then 8 else -- aauv
  if k = 300 then 9 else -- aavv
  if k = 280 then 6 else -- abuu
  if k = 780 then 11 else -- abuv
  if k = 380 then 0 else -- auuu
  if k = 880 then 3 else -- auuv
  if k = 900 then 4 else -- auvv
  if k = 400 then 0 else -- avvv
  if k = 500 then 0 else -- uuuu
  if k = 1000 then 0 else -- uuuv
  if k = 1500 then 4 else -- uuvv
  0

def time4w3 (w : Quad) : ℕ :=
  let k := min (typeCode w ![1,1,5,25,125,625]) (typeCode w ![1,1,25,5,625,125])
  if k = 4 then 10 else -- cccc
  if k = 8 then 13 else -- ccca
  if k = 128 then 8 else -- cccu
  if k = 12 then 13 else -- ccaa
  if k = 32 then 20 else -- ccab
  if k = 132 then 8 else -- ccau
  if k = 152 then 12 else -- ccav
  if k = 252 then 2 else -- ccuu
  if k = 752 then 8 else -- ccuv
  if k = 16 then 13 else -- caaa
  if k = 36 then 21 else -- caab
  if k = 136 then 8 else -- caau
  if k = 176 then 13 else -- caav
  if k = 156 then 11 else -- cabu
  if k = 256 then 0 else -- cauu
  if k = 756 then 7 else -- cauv
  if k = 276 then 3 else -- cavv
  if k = 376 then 0 else -- cuuu
  if k = 876 then 3 else -- cuuv
  if k = 20 then 13 else -- aaaa
  if k = 40 then 21 else -- aaab
  if k = 140 then 8 else -- aaau
  if k = 200 then 13 else -- aaav
  if k = 60 then 28 else -- aabb
  if k = 160 then 11 else -- aabu
  if k = 180 then 17 else -- aabv
  if k = 260 then 0 else -- aauu
  if k = 760 then 0 else -- aauv
  if k = 300 then 4 else -- aavv
  if k = 280 then 0 else -- abuu
  if k = 780 then 0 else -- abuv
  if k = 380 then 0 else -- auuu
  if k = 880 then 3 else -- auuv
  if k = 900 then 3 else -- auvv
  if k = 400 then 0 else -- avvv
  if k = 500 then 0 else -- uuuu
  if k = 1000 then 0 else -- uuuv
  if k = 1500 then 3 else -- uuvv
  0

def time4w4 (w : Quad) : ℕ :=
  let k := min (typeCode w ![1,1,5,25,125,625]) (typeCode w ![1,1,25,5,625,125])
  if k = 4 then 10 else -- cccc
  if k = 8 then 13 else -- ccca
  if k = 128 then 8 else -- cccu
  if k = 12 then 13 else -- ccaa
  if k = 32 then 20 else -- ccab
  if k = 132 then 0 else -- ccau
  if k = 152 then 10 else -- ccav
  if k = 252 then 0 else -- ccuu
  if k = 752 then 0 else -- ccuv
  if k = 16 then 13 else -- caaa
  if k = 36 then 21 else -- caab
  if k = 136 then 0 else -- caau
  if k = 176 then 0 else -- caav
  if k = 156 then 0 else -- cabu
  if k = 256 then 0 else -- cauu
  if k = 756 then 0 else -- cauv
  if k = 276 then 0 else -- cavv
  if k = 376 then 0 else -- cuuu
  if k = 876 then 0 else -- cuuv
  if k = 20 then 13 else -- aaaa
  if k = 40 then 21 else -- aaab
  if k = 140 then 0 else -- aaau
  if k = 200 then 0 else -- aaav
  if k = 60 then 28 else -- aabb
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
  if k = 1500 then 3 else -- uuvv
  0

def time4c0 (_ : Fin 4) (t : Triple) : ℕ :=
  let w : Quad := (0,t)
  let k := min (typeCode w ![1,1,5,25,125,625]) (typeCode w ![1,1,25,5,625,125])
  if k = 4 then 10 else -- cccc
  if k = 8 then 13 else -- ccca
  if k = 128 then 8 else -- cccu
  if k = 12 then 13 else -- ccaa
  if k = 32 then 20 else -- ccab
  if k = 132 then 8 else -- ccau
  if k = 152 then 11 else -- ccav
  if k = 252 then 4 else -- ccuu
  if k = 752 then 8 else -- ccuv
  if k = 16 then 13 else -- caaa
  if k = 36 then 21 else -- caab
  if k = 136 then 8 else -- caau
  if k = 176 then 13 else -- caav
  if k = 156 then 11 else -- cabu
  if k = 256 then 3 else -- cauu
  if k = 756 then 8 else -- cauv
  if k = 276 then 8 else -- cavv
  if k = 376 then 3 else -- cuuu
  if k = 876 then 4 else -- cuuv
  0

set_option maxHeartbeats 16000000 in
theorem time4bridge0 : Bridge time4w0 time4w1 time4c0 := by decide +kernel

def time4c1 (_ : Fin 4) (t : Triple) : ℕ :=
  let w : Quad := (0,t)
  let k := min (typeCode w ![1,1,5,25,125,625]) (typeCode w ![1,1,25,5,625,125])
  if k = 4 then 10 else -- cccc
  if k = 8 then 13 else -- ccca
  if k = 128 then 8 else -- cccu
  if k = 12 then 13 else -- ccaa
  if k = 32 then 20 else -- ccab
  if k = 132 then 8 else -- ccau
  if k = 152 then 12 else -- ccav
  if k = 252 then 4 else -- ccuu
  if k = 752 then 8 else -- ccuv
  if k = 16 then 13 else -- caaa
  if k = 36 then 21 else -- caab
  if k = 136 then 8 else -- caau
  if k = 176 then 13 else -- caav
  if k = 156 then 11 else -- cabu
  if k = 256 then 3 else -- cauu
  if k = 756 then 8 else -- cauv
  if k = 276 then 6 else -- cavv
  if k = 376 then 0 else -- cuuu
  if k = 876 then 4 else -- cuuv
  0

set_option maxHeartbeats 16000000 in
theorem time4bridge1 : Bridge time4w1 time4w2 time4c1 := by decide +kernel

def time4c2 (_ : Fin 4) (t : Triple) : ℕ :=
  let w : Quad := (0,t)
  let k := min (typeCode w ![1,1,5,25,125,625]) (typeCode w ![1,1,25,5,625,125])
  if k = 4 then 10 else -- cccc
  if k = 8 then 13 else -- ccca
  if k = 128 then 8 else -- cccu
  if k = 12 then 13 else -- ccaa
  if k = 32 then 20 else -- ccab
  if k = 132 then 8 else -- ccau
  if k = 152 then 12 else -- ccav
  if k = 252 then 3 else -- ccuu
  if k = 752 then 8 else -- ccuv
  if k = 16 then 13 else -- caaa
  if k = 36 then 21 else -- caab
  if k = 136 then 8 else -- caau
  if k = 176 then 13 else -- caav
  if k = 156 then 11 else -- cabu
  if k = 256 then 3 else -- cauu
  if k = 756 then 7 else -- cauv
  if k = 276 then 4 else -- cavv
  if k = 376 then 0 else -- cuuu
  if k = 876 then 3 else -- cuuv
  0

set_option maxHeartbeats 16000000 in
theorem time4bridge2 : Bridge time4w2 time4w3 time4c2 := by decide +kernel

def time4c3 (_ : Fin 4) (t : Triple) : ℕ :=
  let w : Quad := (0,t)
  let k := min (typeCode w ![1,1,5,25,125,625]) (typeCode w ![1,1,25,5,625,125])
  if k = 4 then 10 else -- cccc
  if k = 8 then 13 else -- ccca
  if k = 128 then 8 else -- cccu
  if k = 12 then 13 else -- ccaa
  if k = 32 then 20 else -- ccab
  if k = 132 then 0 else -- ccau
  if k = 152 then 10 else -- ccav
  if k = 252 then 0 else -- ccuu
  if k = 752 then 0 else -- ccuv
  if k = 16 then 13 else -- caaa
  if k = 36 then 21 else -- caab
  if k = 136 then 0 else -- caau
  if k = 176 then 0 else -- caav
  if k = 156 then 0 else -- cabu
  if k = 256 then 0 else -- cauu
  if k = 756 then 0 else -- cauv
  if k = 276 then 0 else -- cavv
  if k = 376 then 0 else -- cuuu
  if k = 876 then 3 else -- cuuv
  0

set_option maxHeartbeats 16000000 in
theorem time4bridge3 : Bridge time4w3 time4w4 time4c3 := by decide +kernel

set_option maxHeartbeats 16000000 in
theorem time4totals :
    volume4 (fun w => time4w0 w * launch 1 w) = 4182 ∧
    volume4 (fun w => time4w4 w * goal4 1 w) = 4154 := by decide +kernel

theorem time4path : WeightPath 4 time4w0 time4w4 :=
  .step time4bridge0 <|
  .step time4bridge1 <|
  .step time4bridge2 <|
  .step time4bridge3 <|
  .stop _

end ATG.Projective

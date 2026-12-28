module

public import ATG.E.StageWeight

/-! Successive word weights and line centers for a fixed horizon. -/

@[expose] public section

namespace ATG.Projective
open Matrix

def time3w0 (w : Quad) : ℕ :=
  let k := min (typeCode w ![1,1,5,25,125,625]) (typeCode w ![1,1,25,5,625,125])
  if k = 4 then 6 else -- cccc
  if k = 8 then 9 else -- ccca
  if k = 128 then 6 else -- cccu
  if k = 12 then 9 else -- ccaa
  if k = 32 then 14 else -- ccab
  if k = 132 then 6 else -- ccau
  if k = 152 then 8 else -- ccav
  if k = 252 then 2 else -- ccuu
  if k = 752 then 6 else -- ccuv
  if k = 16 then 9 else -- caaa
  if k = 36 then 15 else -- caab
  if k = 136 then 6 else -- caau
  if k = 176 then 9 else -- caav
  if k = 156 then 8 else -- cabu
  if k = 256 then 2 else -- cauu
  if k = 756 then 6 else -- cauv
  if k = 276 then 4 else -- cavv
  if k = 376 then 1 else -- cuuu
  if k = 876 then 3 else -- cuuv
  if k = 20 then 9 else -- aaaa
  if k = 40 then 15 else -- aaab
  if k = 140 then 6 else -- aaau
  if k = 200 then 9 else -- aaav
  if k = 60 then 18 else -- aabb
  if k = 160 then 8 else -- aabu
  if k = 180 then 10 else -- aabv
  if k = 260 then 2 else -- aauu
  if k = 760 then 6 else -- aauv
  if k = 300 then 4 else -- aavv
  if k = 280 then 4 else -- abuu
  if k = 780 then 8 else -- abuv
  if k = 380 then 0 else -- auuu
  if k = 880 then 4 else -- auuv
  if k = 900 then 4 else -- auvv
  if k = 400 then 0 else -- avvv
  if k = 500 then 0 else -- uuuu
  if k = 1000 then 2 else -- uuuv
  if k = 1500 then 2 else -- uuvv
  0

def time3w1 (w : Quad) : ℕ :=
  let k := min (typeCode w ![1,1,5,25,125,625]) (typeCode w ![1,1,25,5,625,125])
  if k = 4 then 6 else -- cccc
  if k = 8 then 9 else -- ccca
  if k = 128 then 6 else -- cccu
  if k = 12 then 9 else -- ccaa
  if k = 32 then 14 else -- ccab
  if k = 132 then 6 else -- ccau
  if k = 152 then 8 else -- ccav
  if k = 252 then 2 else -- ccuu
  if k = 752 then 6 else -- ccuv
  if k = 16 then 9 else -- caaa
  if k = 36 then 15 else -- caab
  if k = 136 then 6 else -- caau
  if k = 176 then 9 else -- caav
  if k = 156 then 8 else -- cabu
  if k = 256 then 2 else -- cauu
  if k = 756 then 6 else -- cauv
  if k = 276 then 3 else -- cavv
  if k = 376 then 0 else -- cuuu
  if k = 876 then 2 else -- cuuv
  if k = 20 then 9 else -- aaaa
  if k = 40 then 15 else -- aaab
  if k = 140 then 6 else -- aaau
  if k = 200 then 9 else -- aaav
  if k = 60 then 18 else -- aabb
  if k = 160 then 8 else -- aabu
  if k = 180 then 10 else -- aabv
  if k = 260 then 2 else -- aauu
  if k = 760 then 6 else -- aauv
  if k = 300 then 4 else -- aavv
  if k = 280 then 2 else -- abuu
  if k = 780 then 8 else -- abuv
  if k = 380 then 0 else -- auuu
  if k = 880 then 2 else -- auuv
  if k = 900 then 4 else -- auvv
  if k = 400 then 0 else -- avvv
  if k = 500 then 0 else -- uuuu
  if k = 1000 then 0 else -- uuuv
  if k = 1500 then 2 else -- uuvv
  0

def time3w2 (w : Quad) : ℕ :=
  let k := min (typeCode w ![1,1,5,25,125,625]) (typeCode w ![1,1,25,5,625,125])
  if k = 4 then 6 else -- cccc
  if k = 8 then 9 else -- ccca
  if k = 128 then 6 else -- cccu
  if k = 12 then 9 else -- ccaa
  if k = 32 then 14 else -- ccab
  if k = 132 then 6 else -- ccau
  if k = 152 then 8 else -- ccav
  if k = 252 then 2 else -- ccuu
  if k = 752 then 4 else -- ccuv
  if k = 16 then 9 else -- caaa
  if k = 36 then 15 else -- caab
  if k = 136 then 6 else -- caau
  if k = 176 then 9 else -- caav
  if k = 156 then 8 else -- cabu
  if k = 256 then 2 else -- cauu
  if k = 756 then 4 else -- cauv
  if k = 276 then 2 else -- cavv
  if k = 376 then 0 else -- cuuu
  if k = 876 then 2 else -- cuuv
  if k = 20 then 9 else -- aaaa
  if k = 40 then 15 else -- aaab
  if k = 140 then 6 else -- aaau
  if k = 200 then 9 else -- aaav
  if k = 60 then 18 else -- aabb
  if k = 160 then 8 else -- aabu
  if k = 180 then 10 else -- aabv
  if k = 260 then 2 else -- aauu
  if k = 760 then 6 else -- aauv
  if k = 300 then 2 else -- aavv
  if k = 280 then 2 else -- abuu
  if k = 780 then 6 else -- abuv
  if k = 380 then 0 else -- auuu
  if k = 880 then 2 else -- auuv
  if k = 900 then 2 else -- auvv
  if k = 400 then 0 else -- avvv
  if k = 500 then 0 else -- uuuu
  if k = 1000 then 0 else -- uuuv
  if k = 1500 then 2 else -- uuvv
  0

def time3w3 (w : Quad) : ℕ :=
  let k := min (typeCode w ![1,1,5,25,125,625]) (typeCode w ![1,1,25,5,625,125])
  if k = 4 then 6 else -- cccc
  if k = 8 then 9 else -- ccca
  if k = 128 then 0 else -- cccu
  if k = 12 then 9 else -- ccaa
  if k = 32 then 14 else -- ccab
  if k = 132 then 0 else -- ccau
  if k = 152 then 6 else -- ccav
  if k = 252 then 0 else -- ccuu
  if k = 752 then 0 else -- ccuv
  if k = 16 then 9 else -- caaa
  if k = 36 then 15 else -- caab
  if k = 136 then 6 else -- caau
  if k = 176 then 6 else -- caav
  if k = 156 then 0 else -- cabu
  if k = 256 then 0 else -- cauu
  if k = 756 then 0 else -- cauv
  if k = 276 then 0 else -- cavv
  if k = 376 then 0 else -- cuuu
  if k = 876 then 0 else -- cuuv
  if k = 20 then 9 else -- aaaa
  if k = 40 then 15 else -- aaab
  if k = 140 then 6 else -- aaau
  if k = 200 then 0 else -- aaav
  if k = 60 then 18 else -- aabb
  if k = 160 then 0 else -- aabu
  if k = 180 then 8 else -- aabv
  if k = 260 then 0 else -- aauu
  if k = 760 then 0 else -- aauv
  if k = 300 then 2 else -- aavv
  if k = 280 then 0 else -- abuu
  if k = 780 then 4 else -- abuv
  if k = 380 then 0 else -- auuu
  if k = 880 then 2 else -- auuv
  if k = 900 then 2 else -- auvv
  if k = 400 then 0 else -- avvv
  if k = 500 then 0 else -- uuuu
  if k = 1000 then 0 else -- uuuv
  if k = 1500 then 0 else -- uuvv
  0

def time3c0 (_ : Fin 4) (t : Triple) : ℕ :=
  let w : Quad := (0,t)
  let k := min (typeCode w ![1,1,5,25,125,625]) (typeCode w ![1,1,25,5,625,125])
  if k = 4 then 6 else -- cccc
  if k = 8 then 9 else -- ccca
  if k = 128 then 6 else -- cccu
  if k = 12 then 9 else -- ccaa
  if k = 32 then 14 else -- ccab
  if k = 132 then 6 else -- ccau
  if k = 152 then 8 else -- ccav
  if k = 252 then 2 else -- ccuu
  if k = 752 then 6 else -- ccuv
  if k = 16 then 9 else -- caaa
  if k = 36 then 15 else -- caab
  if k = 136 then 6 else -- caau
  if k = 176 then 9 else -- caav
  if k = 156 then 8 else -- cabu
  if k = 256 then 2 else -- cauu
  if k = 756 then 6 else -- cauv
  if k = 276 then 4 else -- cavv
  if k = 376 then 0 else -- cuuu
  if k = 876 then 2 else -- cuuv
  0

set_option maxHeartbeats 16000000 in
theorem time3bridge0 : Bridge time3w0 time3w1 time3c0 := by decide +kernel

def time3c1 (_ : Fin 4) (t : Triple) : ℕ :=
  let w : Quad := (0,t)
  let k := min (typeCode w ![1,1,5,25,125,625]) (typeCode w ![1,1,25,5,625,125])
  if k = 4 then 6 else -- cccc
  if k = 8 then 9 else -- ccca
  if k = 128 then 6 else -- cccu
  if k = 12 then 9 else -- ccaa
  if k = 32 then 14 else -- ccab
  if k = 132 then 6 else -- ccau
  if k = 152 then 8 else -- ccav
  if k = 252 then 2 else -- ccuu
  if k = 752 then 4 else -- ccuv
  if k = 16 then 9 else -- caaa
  if k = 36 then 15 else -- caab
  if k = 136 then 6 else -- caau
  if k = 176 then 9 else -- caav
  if k = 156 then 8 else -- cabu
  if k = 256 then 2 else -- cauu
  if k = 756 then 6 else -- cauv
  if k = 276 then 2 else -- cavv
  if k = 376 then 0 else -- cuuu
  if k = 876 then 2 else -- cuuv
  0

set_option maxHeartbeats 16000000 in
theorem time3bridge1 : Bridge time3w1 time3w2 time3c1 := by decide +kernel

def time3c2 (_ : Fin 4) (t : Triple) : ℕ :=
  let w : Quad := (0,t)
  let k := min (typeCode w ![1,1,5,25,125,625]) (typeCode w ![1,1,25,5,625,125])
  if k = 4 then 6 else -- cccc
  if k = 8 then 9 else -- ccca
  if k = 128 then 4 else -- cccu
  if k = 12 then 9 else -- ccaa
  if k = 32 then 14 else -- ccab
  if k = 132 then 4 else -- ccau
  if k = 152 then 6 else -- ccav
  if k = 252 then 0 else -- ccuu
  if k = 752 then 0 else -- ccuv
  if k = 16 then 9 else -- caaa
  if k = 36 then 15 else -- caab
  if k = 136 then 6 else -- caau
  if k = 176 then 6 else -- caav
  if k = 156 then 6 else -- cabu
  if k = 256 then 2 else -- cauu
  if k = 756 then 2 else -- cauv
  if k = 276 then 2 else -- cavv
  if k = 376 then 0 else -- cuuu
  if k = 876 then 2 else -- cuuv
  0

set_option maxHeartbeats 16000000 in
theorem time3bridge2 : Bridge time3w2 time3w3 time3c2 := by decide +kernel

set_option maxHeartbeats 16000000 in
theorem time3totals :
    volume4 (fun w => time3w0 w * launch 1 w) = 2890 ∧
    volume4 (fun w => time3w3 w * goal4 1 w) = 2886 := by decide +kernel

theorem time3path : WeightPath 3 time3w0 time3w3 :=
  .step time3bridge0 <|
  .step time3bridge1 <|
  .step time3bridge2 <|
  .stop _

end ATG.Projective

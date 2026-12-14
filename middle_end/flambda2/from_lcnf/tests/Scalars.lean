/-! Unboxed scalars: fixed-width integers, floats, and structures holding
them. -/

structure Pixel where
  r : UInt8
  g : UInt8
  b : UInt8
  weight : Float
  id : UInt64
  index : USize
  label : String

def Pixel.brightness (p : Pixel) : Float :=
  (p.r.toFloat + p.g.toFloat + p.b.toFloat) * p.weight

def mkPixel (n : Nat) : Pixel :=
  { r := n.toUInt8, g := (n * 2).toUInt8, b := (n * 3).toUInt8,
    weight := 0.5, id := n.toUInt64 * 1000000007, index := n.toUSize,
    label := "p" ++ toString n }

def sumU32 (n : Nat) : UInt32 := Id.run do
  let mut acc : UInt32 := 0
  for i in [0:n] do
    acc := acc * 31 + i.toUInt32
  return acc

def wrap8 (a b : UInt8) : UInt8 := a * b + 200

def mix64 (x : UInt64) : UInt64 :=
  let x := x ^^^ (x >>> 33)
  let x := x * 0xff51afd7ed558ccd
  x ^^^ (x >>> 29)

def hyp (a b : Float) : Float := Float.sqrt (a * a + b * b)

def results : List String :=
  let p := mkPixel 100
  [ toString p.r, toString p.g, toString p.b, toString p.id, toString p.index,
    p.label, toString p.brightness,
    toString (sumU32 1000),
    toString (wrap8 17 19),
    toString (mix64 12345),
    toString (hyp 3 4),
    toString ((2 : Float) / 3),
    toString ((10 : UInt16) - 11),
    toString ((7 : USize) * 6),
    toString (decide ((1.5 : Float) < 2.5)), toString ((255 : UInt8) == 255) ]

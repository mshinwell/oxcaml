/-! Closures, partial application and over-application. -/

def compose (f : β → γ) (g : α → β) : α → γ := fun x => f (g x)

def applyN (n : Nat) (f : α → α) (x : α) : α :=
  match n with
  | 0 => x
  | n + 1 => applyN n f (f x)

def add3 (a b c : Nat) : Nat := a + b + c

def curried : Nat → Nat → Nat := fun a => let k := a * 2; fun b => k + b

def mkCounter (step : Nat) : Nat → List Nat → List Nat :=
  fun start xs => xs.map (fun x => start + step * x)

def pipeline : List (Nat → Nat) := [(· + 1), (· * 2), add3 1 2, curried 5]

def scaleBy (k : Float) : Float → Float := fun x => k * x

def results : List String :=
  [ toString (compose (· + 1) (· * 2) 5),
    toString (applyN 10 (· + 3) 0),
    toString (applyN 3 (compose (· * 2) (· + 1)) 1),
    toString ((add3 1) 2 3), toString ((add3 1 2) 3),
    toString (curried 3 4),
    toString (mkCounter 10 1 [1, 2, 3]),
    toString (pipeline.map (· 10)),
    toString (pipeline.foldl (fun acc f => f acc) 0),
    toString ([1.0, 2.0].map (scaleBy 1.5)),
    toString ((List.range 5).zipWith (· * ·) [5, 4, 3, 2, 1]) ]

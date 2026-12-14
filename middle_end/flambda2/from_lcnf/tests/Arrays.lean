/-! Arrays. -/

def squares (n : Nat) : Array Nat := Id.run do
  let mut a := #[]
  for i in [0:n] do
    a := a.push (i * i)
  return a

def sieve (n : Nat) : Array Bool := Id.run do
  let mut a := Array.replicate (n + 1) true
  a := a.set! 0 false
  a := a.set! 1 false
  for i in [2:n + 1] do
    if a[i]! then
      let mut j := i * i
      while j ≤ n do
        a := a.set! j false
        j := j + i
  return a

def primes (n : Nat) : List Nat :=
  (List.range (n + 1)).filter fun i => (sieve n)[i]!

def results : List String :=
  let a := squares 10
  [ toString a, toString a.size, toString (a.foldl (· + ·) 0),
    toString (a.map (· + 1)), toString a.reverse,
    toString (a[3]!), toString (a[20]?), toString (a.getD 20 7),
    toString (primes 50),
    toString (#[3, 1, 2].qsort (· < ·)),
    toString (#[1, 2, 3] ++ #[4]), toString (#[1, 2, 3].toList),
    toString ((#[1, 2, 3].pop).back?),
    toString (#["a", "b"].contains "b"),
    toString (#[1.5, 2.5].map (· * 2)) ]

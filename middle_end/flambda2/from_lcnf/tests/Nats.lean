/-! Natural numbers and integers, including values needing bignums. -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def fib (n : Nat) : Nat := Id.run do
  let mut a := 0
  let mut b := 1
  for _ in [0:n] do
    (a, b) := (b, a + b)
  return a

def gcd' : Nat → Nat → Nat
  | 0, b => b
  | a + 1, b => gcd' (b % (a + 1)) (a + 1)
termination_by a => a
decreasing_by exact Nat.mod_lt _ (Nat.succ_pos _)

def collatz (n : Nat) (fuel : Nat) : Nat :=
  match fuel with
  | 0 => 0
  | fuel + 1 =>
    if n ≤ 1 then 0
    else if n % 2 == 0 then 1 + collatz (n / 2) fuel
    else 1 + collatz (3 * n + 1) fuel

def results : List String :=
  [ toString (fact 10), toString (fact 25), toString (fact 40),
    toString (fib 50), toString (fib 100), toString (fib 200),
    toString (gcd' 1071 462),
    toString (collatz 27 1000),
    toString (2 ^ 100), toString (2 ^ 100 - 2 ^ 99), toString (2 ^ 64 / 3),
    toString (2 ^ 100 % 1000007),
    toString ((5 : Int) - 8), toString ((-7 : Int) / 2), toString ((-7 : Int) % 2),
    toString ((2 : Int) ^ 70 * -3),
    toString (10 - 20 : Nat),
    toString (Nat.sub 5 3), toString ((7 : Nat) == 7), toString (decide ((3 : Nat) < 2)),
    toString (fact 30 == fact 30), toString (decide (fact 30 < fact 31)),
    toString (Nat.land 0xff0f 0x0ff0), toString (1 <<< 70), toString ((1 <<< 70) >>> 68) ]

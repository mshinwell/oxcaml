/-! Strings and characters. -/

def greet (name : String) : String := "Hello, " ++ name ++ "!"

def countChar (c : Char) (s : String) : Nat :=
  s.foldl (fun n c' => if c == c' then n + 1 else n) 0

def caesar (k : Nat) (s : String) : String :=
  s.map fun c =>
    if c.isLower then Char.ofNat ((c.toNat - 97 + k) % 26 + 97) else c

def results : List String :=
  let s := "héllo wörld"
  [ greet "OxCaml",
    toString s.length, toString s.utf8ByteSize,
    toString (countChar 'l' s),
    caesar 3 "hello, world",
    s.toUpper,
    String.intercalate ", " ["a", "b", "c"],
    toString (decide ("abc" < "abd")), toString ("abc" == "abc"),
    toString ("a,b,,c".splitOn ","),
    toString "12345".toNat!, toString ("x".toNat?),
    String.ofList ['a', 'b', 'c'].reverse,
    toString ("abc".toList),
    ((s.drop 6).take 3).toString,
    toString 'x'.toNat, repr "quote\"d" |> toString ]

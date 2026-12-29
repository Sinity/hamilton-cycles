/-
The kernel checker for the finite cases. A `k`-subset of `{0, …, n-1}` is a number `m < 2 ^ n`,
a set of such subsets is a number with one bit for each `m`.
-/
import Mathlib.Data.Nat.Bitwise

namespace Johnson30

/-- One exchange, for two masks with the same number of ones: clearing the lowest one twice in
`u xor v` leaves nothing. -/
def adjB (u v : ℕ) : Bool :=
  let x := Nat.xor u v
  let y := Nat.land x (Nat.pred x)
  Nat.beq (Nat.land y (Nat.pred y)) 0

/-- Follow the path with digits `c` (base `2 ^ n`) from `v` to `b`, through exactly the vertices
in `R`. -/
def walk (n b : ℕ) (fuel : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
    (fun v R _ => and (Nat.beq v b) (Nat.beq R 0))
    (fun _ ih v R c =>
      let w := Nat.mod c (Nat.pow 2 n)
      and (Nat.beq (Nat.land (Nat.shiftRight R w) 1) 1)
        (and (adjB v w) (ih w (Nat.xor R (Nat.shiftLeft 1 w)) (Nat.shiftRight c n))))
    fuel

/-- For a fixed start `a`, paths to all ends in `B`, each of `p` steps. -/
def ends (n p a R : ℕ) (fuel : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun B _ => Nat.beq B 0)
    (fun _ ih B c =>
      let b := Nat.log2 B
      and (walk n b p a R (Nat.mod c (Nat.pow 2 (Nat.mul n p))))
        (ih (Nat.xor B (Nat.shiftLeft 1 b)) (Nat.shiftRight c (Nat.mul n p))))
    fuel

/-- Paths between all pairs in `A`, within the set `L` of `p + 1` survivors. One number for each
start. -/
def pairsB (n p L : ℕ) : List ℕ → ℕ → Bool
  | [], A => Nat.beq A 0
  | c :: cs, A =>
      and (ends n p (Nat.log2 A) (Nat.xor L (Nat.shiftLeft 1 (Nat.log2 A))) cs.length
          (Nat.xor A (Nat.shiftLeft 1 (Nat.log2 A))) c)
        (pairsB n p L cs (Nat.xor A (Nat.shiftLeft 1 (Nat.log2 A))))

/-- The paths for the fault set `R`, where `V` holds all vertices. -/
def checkRep (n V R p : ℕ) (cs : List ℕ) : Bool := pairsB n p (Nat.xor V R) cs (Nat.xor V R)

/-- Digit `i` of a map of coordinates, base 8. -/
def dig (q i : ℕ) : ℕ := Nat.mod (Nat.shiftRight q (Nat.mul 3 i)) 8

/-- The image of the mask `m` under `dig q`, for coordinates below `i`. -/
def pm (q m : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => cond (Nat.testBit m i) (Nat.lor (pm q m i) (Nat.shiftLeft 1 (dig q i))) (pm q m i)

/-- `T` is `acc` with the images of the masks in `M`. -/
def imgB (n q T : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, M, acc => and (Nat.beq M 0) (Nat.beq acc T)
  | f + 1, M, acc =>
      and (Nat.testBit M (Nat.log2 M))
        (imgB n q T f (Nat.xor M (Nat.shiftLeft 1 (Nat.log2 M)))
          (Nat.lor acc (Nat.shiftLeft 1 (pm q (Nat.log2 M) n))))

/-- Each vertex in `A` added to `R` (with `d` elements) is taken to a member of `next`. -/
def rowB (n d R : ℕ) (next : List ℕ) : List ℕ → ℕ → Bool
  | [], A => Nat.beq A 0
  | t :: ts, A =>
      and (Nat.beq (pm (Nat.div t 256) (Nat.pred (Nat.pow 2 n)) n) (Nat.pred (Nat.pow 2 n)))
        (and (imgB n (Nat.div t 256) (next.getD (Nat.mod t 256) 0) (d + 1)
              (Nat.xor R (Nat.shiftLeft 1 (Nat.log2 A))) 0)
          (and (Nat.blt (Nat.mod t 256) next.length)
            (rowB n d R next ts (Nat.xor A (Nat.shiftLeft 1 (Nat.log2 A))))))

/-- The transitions from one level of representatives to the next. -/
def levelB (n V d : ℕ) (next : List ℕ) : List ℕ → List (List ℕ) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | R :: Rs, t :: ts =>
      and (Nat.blt R (Nat.pow 2 (Nat.pow 2 n)))
        (and (rowB n d R next t (Nat.xor V R)) (levelB n V d next Rs ts))

/-- `V` holds exactly the masks with `k` ones. -/
def fullB (n k V : ℕ) : Bool :=
  (List.range (2 ^ n)).all fun m =>
    V.testBit m == (((List.range n).filter fun i => m.testBit i).length == k)

end Johnson30

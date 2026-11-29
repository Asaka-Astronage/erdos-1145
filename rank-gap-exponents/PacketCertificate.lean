import Mathlib

namespace PacketCertificate
abbrev State := List Nat

def table : List (State × Int) := [
  ([0, 0, 0, 0], 17),
  ([0, 3, 2, 2], -134),
  ([1, 4, 1, 1], 414),
  ([2, 2, 2, 1], -168),
  ([4, 4, 4, 2], -168),
  ([4, 4, 4, 1], 0),
  ([2, 2, 2, 0], -56),
  ([4, 4, 4, 0], -151),
  ([2, 3, 0, 1], 0),
  ([3, 2, 2, 0], -134),
  ([4, 1, 1, 0], 263),
  ([4, 4, 3, 2], -112),
  ([2, 2, 1, 0], 0),
  ([4, 4, 3, 1], -112),
  ([4, 4, 3, 0], -224),
  ([4, 4, 2, 0], -112),
  ([4, 4, 1, 0], 56),
  ([2, 2, 0, 0], 0),
  ([4, 4, 2, 1], -112),
  ([4, 4, 0, 0], -95),
  ([3, 0, 1, 0], 0),
  ([3, 3, 3, 2], -474),
  ([1, 1, 0, 0], 319),
  ([4, 3, 2, 0], -56),
  ([2, 1, 0, 0], 0),
  ([2, 4, 2, 2], -224),
  ([4, 3, 2, 1], -56),
  ([4, 4, 0, 1], 56),
  ([4, 3, 1, 0], -56),
  ([4, 3, 0, 0], -168),
  ([4, 2, 0, 0], -56),
  ([4, 1, 0, 0], 112),
  ([2, 0, 0, 0], 0),
  ([2, 3, 2, 2], -302),
  ([3, 4, 1, 1], 26),
  ([4, 2, 2, 1], -56),
  ([4, 2, 2, 0], -56),
  ([4, 3, 0, 1], -56),
  ([4, 2, 1, 0], -56),
  ([4, 0, 0, 0], -39),
  ([0, 1, 0, 0], 168),
  ([0, 4, 2, 2], 0),
  ([2, 3, 2, 1], -168),
  ([3, 3, 2, 0], -237),
  ([1, 0, 0, 0], 168),
  ([1, 3, 2, 2], 17),
  ([2, 4, 1, 1], 95),
  ([3, 2, 2, 1], -17),
  ([3, 3, 0, 1], 0),
  ([3, 2, 0, 0], 0),
  ([3, 2, 1, 0], 0),
  ([4, 0, 1, 0], 112),
  ([3, 1, 0, 0], 0),
  ([3, 0, 0, 0], -112)]

def profiles : List (List Nat × Int) :=
  [([1,0,3,2,2],0), ([1,1,4,1,1],548), ([1,2,2,2,1],-34),
   ([2,2,2,2,0],-112), ([2,2,3,0,1],0)]

-- All ordered sequences of at most four new packets. Illegal prefixes can only grow.
def checkFrom (height : Int) (load : List Nat) (cost : Int) (depth : Nat) : Bool :=
  if load.any (fun x => x > 4) then true else
  let next := load.tail
  let y : Int := (load.headD 0 : Nat)
  let boundary : Int := if y == 0 then 720 else 0
  let step := table.any fun entry =>
    entry.1 == next && decide (5*(5*y-12)^2 ≤ 94*y+cost+height-entry.2+boundary)
  match depth with
  | 0 => step
  | n+1 => step && profiles.all (fun w =>
      checkFrom height (List.zipWith (·+·) load w.1) (cost+w.2) n)

def row (pair : State × Int) : Bool := checkFrom pair.2 (pair.1 ++ [0]) 0 4

theorem all_transitions : table.all row = true := by decide +kernel

theorem initial_available : table.any (fun entry => entry.1 == [0,0,0,0]) = true := by decide

#print axioms all_transitions
#print axioms initial_available
end PacketCertificate

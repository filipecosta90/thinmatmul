import ThinMatmul.PackedLinkNatural

/-! Consume a prefix of one adaptive policy, retaining the policy
on all remaining ranks after the chosen exchanges. -/
namespace ThinMatmul.LiveCap.Inventory
open PackedHistory (Batch Active Rank Policy History)

inductive Segment :
    {bs : List Batch} → Policy Nat bs → History bs →
    {qs : List Batch} → Policy Nat qs →
    {rs : List Batch} → Policy Nat rs → Prop
  | nil {qs : List Batch} (Q : Policy Nat qs) : Segment (bs:=[]) () () Q Q
  | cons {b : Batch} {bs qs rs : List Batch} (A : Active Nat b)
      (P : List Nat → Policy Nat bs) (h : Rank b) (v : History bs)
      (Q : List Nat → Policy Nat qs) {R : Policy Nat rs}
      (tail : Segment (P (A.exchange h)) v (Q (A.exchange h)) R) :
      Segment (bs:=b::bs) (A,P) (h,v) (qs:=b::qs) (A,Q) R

end ThinMatmul.LiveCap.Inventory

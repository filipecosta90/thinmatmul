import WindowFileBound

/-! On every retained page the emitted metadata, all address tables,
all signed edge coordinates, mask endpoints, masks and exact grades
have one lossless representation. We charge for writing the bitstream,
the normalization of empty intervals and the probes for tabulation. -/
set_option autoImplicit false
set_option maxRecDepth 6600
set_option maxHeartbeats 2600000
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale SmoothOrders Writing Writing.Writer
open Cascade.Compile (Poly)
open IntegralAlgebra.Recover.Bits (Word)
variable {I x y k m n d L t N C D : ℕ} {hn : 513 ≤ n} {j : Fin (n+1)}

def fullLimit (C D N : ℕ) :=
  let M := viewBase C D N
  viewLimit C D N + 4*M + Writing.limit M

theorem fullLimit_poly (C D : ℕ) : Poly (fullLimit C D) := by
  let c := Poly.constant
  have h : Poly (viewBase C D) :=
    ((((c 2).add ((c C).mul Poly.linear)).add
      (Poly.linear.power C)).add (Poly.linear.power 2456)).add (regBound_poly C D)
  have many {f : ℕ → ℕ} (p : Poly f) :
      Poly (fun N => repeatFee (viewBase C D N) (f N)) :=
    (h.mul (p.add (c 1))).add (c 1)
  let z := ((h.mul h).add h).add (c 3)
  let l := z.add (many z)
  let a := many (many (l.add (many l)))
  let mask := z.add (z.add (z.add ((many (z.add z)).add (many (c 1)))))
  let f := many z
  let p := z.add (z.add z)
  let tab := f.add ((many (z.add (c 1))).add (a.add (a.add (a.add
    ((many (p.add (c 1))).add (f.add (f.add ((many p).add (many mask)))))))))
  let top := z.add (z.add (z.add (z.add (z.add (z.add (z.add (z.add (z.add z))))))))
  exact ((viewLimit_poly C D).add ((c 4).mul h)).add (top.add tab)

theorem pageFull_poly (C D : ℕ) : Poly (fun N => fullLimit C D (8*N)) := by
  obtain ⟨p,h⟩ := fullLimit_poly C D
  obtain ⟨r,g⟩ := ((((Poly.constant 8).mul Poly.linear).add (Poly.constant 2)).power p)
  exact ⟨r,fun N => (h (8*N)).trans (g N)⟩

end ThinMatmul.BudgetTransfer.Flat

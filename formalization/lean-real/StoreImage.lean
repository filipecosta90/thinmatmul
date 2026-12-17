import StorePayload
import FiniteCatalog

/-! The three reservoirs and the rate become one finite string.
All real parameters have disappeared from the representation. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
namespace ThinMatmul.BudgetTransfer.Flat.Stored
variable {n : ℕ}

scoped instance entry : Encodable (Entry n) :=
  Encodable.ofEquiv (Σ I x y k : ℕ, Table (primes n).size (Σ m : ℕ, Data I x y k m))
    ⟨fun a => ⟨a.I,a.x,a.y,a.k,a.table⟩,
      fun ⟨i,x,y,k,t⟩ => ⟨i,x,y,k,t⟩,fun _ => rfl,fun _ => rfl⟩

abbrev Rows (n : ℕ) := Table (depths n).size (Entry n)

structure Image where
  n : ℕ
  mid : ℕ
  bot : ℕ
  C : ℕ
  L : ℕ
  rate : ℕ
  topRows : List (Rows n)
  midRows : List (Rows mid)
  botRows : List (Rows bot)

scoped instance image : Encodable Image :=
  Encodable.ofEquiv (Σ i j k : ℕ, ℕ × ℕ × ℕ × List (Rows i) × List (Rows j) × List (Rows k))
    ⟨fun a => ⟨a.n,a.mid,a.bot,a.C,a.L,a.rate,a.topRows,a.midRows,a.botRows⟩,
      fun ⟨i,j,k,c,l,r,p,q,u⟩ => ⟨i,j,k,c,l,r,p,q,u⟩,fun _ => rfl,fun _ => rfl⟩

def save (p : Image) : List Bool :=
  (Nat.digits 2 (Encodable.encode p)).map fun d => decide (d = 1)

def readImage (xs : List Bool) : Option Image :=
  Encodable.decode (Nat.ofDigits 2 (xs.map Bool.toNat))

theorem restore (p : Image) : readImage (save p) = some p := by
  have e (m : ℕ) :
      ((Nat.digits 2 m).map fun d => decide (d = 1)).map Bool.toNat = Nat.digits 2 m := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (l:=Nat.digits 2 m)]
    apply List.map_congr_left
    intro i hi
    have u := Nat.digits_lt_base (by decide : 1 < 2) hi
    interval_cases i <;> rfl
  rw [readImage,save,e,Nat.ofDigits_digits,Encodable.encodek]

end ThinMatmul.BudgetTransfer.Flat.Stored

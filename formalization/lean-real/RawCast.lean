import RawBank

/-! Rewriting the linear form in a certificate never changes the
physical address used to find it. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 4400
namespace ThinMatmul.RawPort
open Lean.Grind Transpose GroupedRect Addressed PacketRecovery
open BoundedBank (Allowed)
universe w
variable {K : Type w} [Lean.Grind.CommRing K] {ok : K → Prop}
  {I J L O T : Type} {p q r z u v : ℕ}
  {A B C : Safe ok I}


theorem mpr_val {f g : (I → K) → K} (e : A.Has f = A.Has g)
    (x : A.Has g) (h : f = g) : (e.mpr x).val = x.val := by subst f; rfl

theorem mp_val {f g : (I → K) → K} (e : A.Has f = A.Has g)
    (x : A.Has f) (h : f = g) : (e.mp x).val = x.val := by subst f; rfl

end ThinMatmul.RawPort

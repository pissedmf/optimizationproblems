module

public import BoxMoments.Local.Leading

/-!
# The two normalized factors attached to a certified point
-/

@[expose] public section

noncomputable section

open Polynomial

namespace BoxMoments.Pairing.Local

variable {p s q H K h D A : ℕ} {c d : ZMod q} {z : ℤ × ℤ} {k : Key}

def F (W : Witness c d H K h D A z) := factorP c.val d.val z W.P

def G (W : Witness c d H K h D A z) := factorQ c.val d.val z W.Q

def principal (p s : ℕ) (k : Key) (W : Witness c d H K h D A z) :=
  leading p (s+ord p k.X) (s+ord p k.Y) k.first k.second (F W) (G W)

theorem normalized [NeZero q] (W : Witness c d H K h D A z)
    (hp : p.Prime) (hc : Regular p c.val) (hd : Regular p d.val)
    (hu : IsUnit (z.1 : ZMod q)) (hv : IsUnit (z.2 : ZMod q))
    (hz : Clean c.val d.val p s z) (hk : W.entry.key q = k) (hs : Scaled p k W.entry) :
    Conditions p k.m k.n (s + ord p k.X) (s + ord p k.Y) (s + ord p h) (s + ord p q)
      (F W) (G W) := by
  have hn := hz.order.ne_zero
  constructor
  · rw [F,factorP,factor_degree _ hn]
    exact congrArg Key.m hk
  · rw [G,factorQ,factor_degree _ hn]
    exact congrArg Key.n hk
  · rw [F,factorP,factor_zero]
    exact hd.mul (hz.x.pow hp _) hp
  · rw [G,factorQ,factor_zero]
    exact hc.mul (hz.y.pow hp _) hp
  · rw [F,factorP,factor_lead _ hn W.varies.1]
    exact (exact_mul hp hz.order hs.x).1
  · rw [G,factorQ,factor_lead _ hn W.varies.2]
    exact (exact_mul hp hz.order hs.y).1
  · exact factor_high _ hz.order fun j => (ord_dvd _ _).trans (W.left j)
  · exact factor_high _ hz.order fun j => (ord_dvd _ _).trans (W.right j)
  · exact product_precision W hu hv hz.order

def leftFactor (p : ℕ) (k : Key) (c : ℤ) := strip p (ord p k.X) k.X ^ k.first * c^k.second

def rightFactor (p : ℕ) (k : Key) (d : ℤ) := strip p (ord p k.Y) k.Y ^ k.second * d^k.first

def combined (c d : ℤ) (p s : ℕ) (k : Key) (e : Entry) (z : ℤ × ℤ) : ℤ × ℤ :=
  (psiNum c d p s k.first k.second z * (e.pair k).1^k.first,
    psiDen c d p s k.first k.second z * (e.pair k).2^k.second)

theorem principal_eq (W : Witness c d H K h D A z) (hp : p.Prime)
    (hz : Clean c.val d.val p s z) (hs : Scaled p k W.entry) :
    principal p s k W =
      Prod.map (leftFactor p k c.val * ·) (rightFactor p k d.val * ·)
        (combined c.val d.val p s k W.entry z) := by
  have hu : (centred W.P).leadingCoeff = W.entry.u := rfl
  have hv : (centred W.Q).leadingCoeff = W.entry.v := rfl
  rw [principal,leading,F,G,factorP,factorQ,factor_zero,factor_zero,
    factor_lead _ hz.order.ne_zero W.varies.1,factor_lead _ hz.order.ne_zero W.varies.2,
    hu,hv,(exact_mul hp hz.order hs.x).2,(exact_mul hp hz.order hs.y).2,hs.first,hs.second]
  simp only [leftFactor,rightFactor,combined,Prod.map_apply,psiNum,psiDen,digit,
    mul_pow,pow_mul,Prod.mk.injEq]
  constructor <;> ring

end BoxMoments.Pairing.Local
